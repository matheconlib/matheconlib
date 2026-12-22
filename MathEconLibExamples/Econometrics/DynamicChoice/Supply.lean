/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.NormNum

/-!
# Dynamic supply conditional on a demand response

Demand is supplied at every public state and action profile, including deviations.
The kernel contains discounted transition weights on a finite state grid. Actions,
firms, and demand outcomes need not be finite. The deviation relation specifies
which profiles change only the deviating firm's feasible action.

Equilibrium here means feasible stationary policies, value realization, and the
one-step deviation inequalities conditional on the supplied demand response.
The results neither assert existence nor identify a stochastic infinite-horizon
equilibrium without additional discounting and transition assumptions.
-/

@[expose] public section

noncomputable section

namespace MathEconLib.Examples.Econometrics.DynamicChoice.Supply

variable {I S P Y : Type*} [Fintype S]

/-- Supply primitives; `kernel` already includes discounting. No probability or
sign restriction is needed for the algebraic results below. -/
structure Primitives (I S P Y : Type*) where
  /-- Firm payoff at this profile given its induced demand. -/
  flow : I → S → P → Y → ℝ
  /-- Discounted transition weights indexed by current and next public states. -/
  kernel : S → P → Y → S → ℝ
  /-- Profiles that can be played in the current state. -/
  feasible : S → P → Prop
  /-- Allowable changes by one firm relative to the incumbent profile. -/
  deviation : I → S → P → P → Prop

/-- Continuation evaluated at the demand and transition induced by this profile. -/
def continuation (M : Primitives I S P Y) (D : S → P → Y)
    (V : I → S → ℝ) (i : I) (s : S) (p : P) : ℝ :=
  ∑ t, M.kernel s p (D s p) t * V i t

/-- Flow plus discounted continuation, recomputing demand for deviations. -/
def payoff (M : Primitives I S P Y) (D : S → P → Y)
    (V : I → S → ℝ) (i : I) (s : S) (p : P) : ℝ :=
  M.flow i s p (D s p) + continuation M D V i s p

/-- Stationary supply equilibrium conditional on a full demand response. -/
structure IsEquilibrium (M : Primitives I S P Y) (D : S → P → Y)
    (policy : S → P) (V : I → S → ℝ) : Prop where
  /-- Profiles that can be played in the current state. -/
  feasible : ∀ s, M.feasible s (policy s)
  realizes : ∀ i s, V i s = payoff M D V i s (policy s)
  optimal : ∀ i s p, M.feasible s p → M.deviation i s (policy s) p →
    payoff M D V i s p ≤ V i s

/-- Demand agreement at a profile preserves its whole one-step payoff. -/
theorem payoff_eq_of_demand_eq (M : Primitives I S P Y) {D E : S → P → Y}
    (V : I → S → ℝ) (i : I) (s : S) (p : P) (h : D s p = E s p) :
    payoff M D V i s p = payoff M E V i s p := by
  simp only [payoff, continuation, h]

/-- Only on-policy and feasible unilateral-deviation demand agreement is needed. -/
theorem IsEquilibrium.replace_demand {M : Primitives I S P Y} {D E : S → P → Y}
    {policy : S → P} {V : I → S → ℝ} (h : IsEquilibrium M D policy V)
    (hon : ∀ s, D s (policy s) = E s (policy s))
    (hoff : ∀ i s p, M.feasible s p → M.deviation i s (policy s) p → D s p = E s p) :
    IsEquilibrium M E policy V := by
  refine ⟨h.feasible, ?_, ?_⟩
  · intro i s
    exact (h.realizes i s).trans (payoff_eq_of_demand_eq M V i s (policy s) (hon s))
  · intro i s p hp hd
    rw [← payoff_eq_of_demand_eq M V i s p (hoff i s p hp hd)]
    exact h.optimal i s p hp hd

/-- Agreement at every feasible profile gives an equivalent equilibrium test. -/
theorem isEquilibrium_iff_of_demand_eq {M : Primitives I S P Y} {D E : S → P → Y}
    (policy : S → P) (V : I → S → ℝ)
    (h : ∀ s p, M.feasible s p → D s p = E s p) :
    IsEquilibrium M D policy V ↔ IsEquilibrium M E policy V := by
  constructor
  · intro he
    exact he.replace_demand (fun s => h s _ (he.feasible s)) (fun _ s p hp _ => h s p hp)
  · intro he
    exact he.replace_demand (fun s => (h s _ (he.feasible s)).symm)
      (fun _ s p hp _ => (h s p hp).symm)

/-- Flow-profit optimality over the same feasible unilateral deviations. -/
def IsStaticOptimal (M : Primitives I S P Y) (D : S → P → Y) (policy : S → P) : Prop :=
  ∀ i s p, M.feasible s p → M.deviation i s (policy s) p →
    M.flow i s p (D s p) ≤ M.flow i s (policy s) (D s (policy s))

/-- When continuation agrees along unilateral deviations, dynamic optimality
reduces exactly to static flow-profit maximization plus value realization. -/
theorem isEquilibrium_iff_static_of_continuation_eq (M : Primitives I S P Y)
    (D : S → P → Y) (policy : S → P) (V : I → S → ℝ)
    (hc : ∀ i s p, M.feasible s p → M.deviation i s (policy s) p →
      continuation M D V i s p = continuation M D V i s (policy s)) :
    IsEquilibrium M D policy V ↔
      (∀ s, M.feasible s (policy s)) ∧
      (∀ i s, V i s = payoff M D V i s (policy s)) ∧ IsStaticOptimal M D policy := by
  constructor
  · intro h
    refine ⟨h.feasible, h.realizes, ?_⟩
    intro i s p hp hd
    have hh := h.optimal i s p hp hd
    rw [h.realizes i s] at hh
    simpa only [payoff, hc i s p hp hd, add_le_add_iff_right] using hh
  · rintro ⟨hf, hv, hs⟩
    refine ⟨hf, hv, ?_⟩
    intro i s p hp hd
    rw [hv i s]
    simpa only [payoff, hc i s p hp hd, add_le_add_iff_right] using hs i s p hp hd

/-- A zero discounted kernel reduces equilibrium to flow realization and static
profit maximization, with no restriction on how demand reacts to deviations. -/
theorem isEquilibrium_iff_static_of_kernel_zero (M : Primitives I S P Y)
    (D : S → P → Y) (policy : S → P) (V : I → S → ℝ)
    (hk : ∀ s p y t, M.kernel s p y t = 0) :
    IsEquilibrium M D policy V ↔
      (∀ s, M.feasible s (policy s)) ∧
      (∀ i s, V i s = M.flow i s (policy s) (D s (policy s))) ∧
      IsStaticOptimal M D policy := by
  have hc : ∀ i s p, continuation M D V i s p = 0 := by
    intros
    simp [continuation, hk]
  simpa only [payoff, hc, add_zero] using
    isEquilibrium_iff_static_of_continuation_eq M D policy V
      (fun i s p _ _ => (hc i s p).trans (hc i s (policy s)).symm)

/-! A concrete failure of on-policy agreement alone. One firm chooses a Boolean
profile, receives demand as profit, and has zero continuation. -/

private def counterModel : Primitives Unit Unit Bool ℝ where
  flow := fun _ _ _ y => y
  kernel := fun _ _ _ _ => 0
  feasible := fun _ _ => True
  deviation := fun _ _ _ _ => True

/-- Two demands coincide at the incumbent profile, but one admits a profitable
deviation. Thus checking consumer demand only at observed prices is insufficient. -/
theorem on_policy_agreement_insufficient :
    ∃ (M : Primitives Unit Unit Bool ℝ) (D E : Unit → Bool → ℝ)
      (policy : Unit → Bool) (V : Unit → Unit → ℝ),
      (∀ s, D s (policy s) = E s (policy s)) ∧
      IsEquilibrium M D policy V ∧ ¬ IsEquilibrium M E policy V := by
  refine ⟨counterModel, (fun _ _ => 0), (fun _ p => if p then 1 else 0),
    (fun _ => false), (fun _ _ => 0), ?_, ?_, ?_⟩
  · intro s
    rfl
  · refine ⟨fun _ => trivial, ?_, ?_⟩
    · intro i s
      simp [payoff, continuation, counterModel]
    · intro i s p _ _
      simp [payoff, continuation, counterModel]
  · intro h
    have hh := h.optimal () () true trivial trivial
    norm_num [payoff, continuation, counterModel] at hh

end MathEconLib.Examples.Econometrics.DynamicChoice.Supply
