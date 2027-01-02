/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.StochasticBellman
public import MathEconLib.Probability.FinDist.Map

/-!
# Relabeling feasible action fibers in stochastic control

A state map and state-dependent bijections of its feasible action fibers
transport rewards and transition laws. Bellman and fixed-policy updates then
commute with the state map, preserving finite-horizon values and all optimal
actions, including ties. Unlike same-action state aggregation, this permits
different action carriers or a genuine permutation of actions.

For a symmetry of a single model, the value is invariant but an equivariant
deterministic optimal selector need not exist: action stabilizers may act
without fixed points. This is a symmetry-transport result, not a conservation
law for a continuous dynamical system.
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability NNReal

namespace MathEconLib.DynamicProgramming.StochasticBellman

variable {S T A B : Type*} [Fintype S] [Fintype T] [DecidableEq T]

/-- A state map with an exact action-fiber relabeling. No new control model is
needed; all feasibility, returns and rows are those of the native models. -/
structure ActionFiberTransport (M : Model S A) (Q : Model T B) (q : S → T) where
  /-- Statewise bijection between the source and destination feasible action fibers. -/
  action : ∀ s, ↥(M.menu s) ≃ ↥(Q.menu (q s))
  reward_eq : ∀ s (a : ↥(M.menu s)), M.reward s a.val = Q.reward (q s) (action s a).val
  row_eq : ∀ s (a : ↥(M.menu s)), (M.row s a.val).map q = Q.row (q s) (action s a).val

variable {M : Model S A} {Q : Model T B} {q : S → T}
  (h : ActionFiberTransport M Q q) (β : ℝ≥0)

theorem ActionFiberTransport.score_transport (v : T → ℝ) (s : S) (a : ↥(M.menu s)) :
    score M β (v ∘ q) s a.val = score Q β v (q s) (h.action s a).val := by
  rw [score, score, ← FinDist.expect_map (M.row s a.val) q v,
    h.reward_eq s a, h.row_eq s a]

include h

/-- The native Bellman operator commutes with state transport even when the
action carriers differ and each state uses a different action bijection. -/
theorem ActionFiberTransport.bellman_transport (v : T → ℝ) :
    bellman M β (v ∘ q) = bellman Q β v ∘ q := by
  funext s
  change bellman M β (v ∘ q) s = bellman Q β v (q s)
  obtain ⟨a, ha, he⟩ := attained M β (v ∘ q) s
  obtain ⟨b, hb, hf⟩ := attained Q β v (q s)
  let a' : ↥(M.menu s) := ⟨a, ha⟩
  let b' : ↥(Q.menu (q s)) := ⟨b, hb⟩
  have h₁ : bellman M β (v ∘ q) s ≤ bellman Q β v (q s) := calc
    _ = score M β (v ∘ q) s a' := he
    _ = score Q β v (q s) (h.action s a') := h.score_transport β v s a'
    _ ≤ _ := score_le_bellman Q β v (q s) (h.action s a').property
  have h₂ : bellman Q β v (q s) ≤ bellman M β (v ∘ q) s := calc
    _ = score Q β v (q s) b' := hf
    _ = score Q β v (q s) (h.action s ((h.action s).symm b')) := by
      rw [Equiv.apply_symm_apply]
    _ = score M β (v ∘ q) s ((h.action s).symm b') :=
      (h.score_transport β v s ((h.action s).symm b')).symm
    _ ≤ _ := score_le_bellman M β (v ∘ q) s ((h.action s).symm b').property
  exact le_antisymm h₁ h₂

/-- Pull back a feasible policy by the inverse action relabeling. -/
def ActionFiberTransport.pullPolicy (π : ∀ t, ↥(Q.menu t)) (s : S) : ↥(M.menu s) :=
  (h.action s).symm (π (q s))

/-- The native fixed-policy evaluation step also commutes with this pullback. -/
theorem ActionFiberTransport.policyStep_transport (π : ∀ t, ↥(Q.menu t)) (v : T → ℝ) :
    policyStep M β (fun s => (h.pullPolicy π s).val) (v ∘ q) =
      policyStep Q β (fun t => (π t).val) v ∘ q := by
  funext s
  unfold policyStep
  change score M β (v ∘ q) s (h.pullPolicy π s).val = score Q β v (q s) (π (q s)).val
  rw [h.score_transport β v s (h.pullPolicy π s)]
  simp [ActionFiberTransport.pullPolicy]

/-- Exact finite-horizon transport with any supplied terminal value. -/
theorem ActionFiberTransport.horizon_transport (v : T → ℝ) (n : ℕ) :
    (bellman M β)^[n] (v ∘ q) = (bellman Q β)^[n] v ∘ q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, h.bellman_transport]

/-- Every fixed policy transports its finite-horizon evaluation as well. -/
theorem ActionFiberTransport.policyHorizon_transport (π : ∀ t, ↥(Q.menu t))
    (v : T → ℝ) (n : ℕ) :
    (policyStep M β (fun s => (h.pullPolicy π s).val))^[n] (v ∘ q) =
      (policyStep Q β (fun t => (π t).val))^[n] v ∘ q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, h.policyStep_transport]

/-- A discounted fixed point is also transported exactly. -/
theorem ActionFiberTransport.value_transport (hβ : β < 1) :
    valueFunction M β hβ = valueFunction Q β hβ ∘ q := by
  symm
  apply (contracts M β hβ).fixedPoint_unique
  change bellman M β (valueFunction Q β hβ ∘ q) = valueFunction Q β hβ ∘ q
  rw [h.bellman_transport β, fixed]

/-- Relabeling bijects the optimal action fibers, not merely optimal values. -/
theorem ActionFiberTransport.optimal_iff (v : T → ℝ) (s : S) (a : ↥(M.menu s)) :
    score M β (v ∘ q) s a.val = bellman M β (v ∘ q) s ↔
      score Q β v (q s) (h.action s a).val = bellman Q β v (q s) := by
  simp only [h.score_transport β v s a, h.bellman_transport β v, Function.comp_apply]

omit h

section Symmetry

variable [DecidableEq S] {e : S ≃ S}
  (symmetry : ActionFiberTransport M M e)

include symmetry

/-- An invariant terminal table gives invariant values at every finite
horizon under any supplied exact symmetry. -/
theorem ActionFiberTransport.horizon_invariant (v : S → ℝ)
    (hv : v ∘ e = v) (n : ℕ) :
    (bellman M β)^[n] v ∘ e = (bellman M β)^[n] v := by
  have hh := symmetry.horizon_transport β v n
  exact hh.symm.trans (by rw [hv])

/-- Infinite-horizon discounted value invariance uses the native contraction,
irrespective of how tied optimal actions are chosen. -/
theorem ActionFiberTransport.value_invariant (hβ : β < 1) :
    valueFunction M β hβ ∘ e = valueFunction M β hβ :=
  (symmetry.value_transport β hβ).symm

end Symmetry

end MathEconLib.DynamicProgramming.StochasticBellman
