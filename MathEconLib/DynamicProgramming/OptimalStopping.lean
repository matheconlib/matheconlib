/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.DynamicProgramming.Bellman
public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Data.Finset.Max

/-!
# Finite stationary optimal stopping

Stopping pays the exit value immediately and ends the problem. Continuing
pays the current flow and draws a new state. Optimality compares stationary
rules at every starting state, using their discounted fixed points.

## References

* Sargent and Stachurski, *Dynamic Programming*, Proposition 4.1.3.
  <https://quantecon.github.io/book-dp1/ch-opt-stop/>
* Robert Kirkby, LeanEconomics, finite optimal stopping, in particular
  `isOptimal_iff_isGreedy`. Adapted to finite distributions and zero discount.
  <https://github.com/LeanEconomics/DynamicProgramming/tree/0d9ef27d23dede6661b9ffeb71d653cf37a426cc/FiniteStates/OptimalStopping>
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability NNReal

namespace MathEconLib.DynamicProgramming.OptimalStopping

/-- A finite offer process with a terminal payment and a continuation flow. -/
structure Model (S : Type*) [Fintype S] where
  /-- Capitalized payoff on acceptance. -/
  exit : S → ℝ
  /-- Immediate payoff on rejection. -/
  flow : S → ℝ
  /-- Next state conditional on rejection. -/
  row : S → FinDist S

variable {S : Type*} [Fintype S] (M : Model S) (β : ℝ≥0)

/-- Value of waiting one period. -/
def waitValue (v : S → ℝ) (s : S) := M.flow s + (β : ℝ) * (M.row s).expect v

/-- Optimal update at a proposed continuation. -/
def bellman (v : S → ℝ) (s : S) := max (M.exit s) (waitValue M β v s)

/-- A stationary rule chooses true to stop and false to wait. -/
def policyStep (π : S → Bool) (v : S → ℝ) (s : S) :=
  if π s then M.exit s else waitValue M β v s

/-- Either decision is greedy at a tie. -/
def IsGreedy (π : S → Bool) (v : S → ℝ) := policyStep M β π v = bellman M β v

/-- A specific greedy selection that accepts ties. -/
def stopOnTies (v : S → ℝ) (s : S) : Bool := decide (waitValue M β v s ≤ M.exit s)

theorem stopOnTies_isGreedy (v : S → ℝ) : IsGreedy M β (stopOnTies M β v) v := by
  funext s
  by_cases h : waitValue M β v s ≤ M.exit s
  · simp [policyStep, bellman, stopOnTies, h]
  · simp [policyStep, bellman, stopOnTies, h, max_eq_right (le_of_not_ge h)]

private theorem wait_lipschitz (s : S) :
    LipschitzWith β (fun v ↦ waitValue M β v s) := by
  apply LipschitzWith.of_dist_le_mul
  intro v w
  have h := (M.row s).abs_expect_sub_le_of_forall v w (C := ‖v - w‖)
    (fun i ↦ by simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (v - w) i)
  simp only [waitValue, dist_eq_norm, add_sub_add_left_eq_sub, ← mul_sub,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg β.coe_nonneg]
  exact mul_le_mul_of_nonneg_left h β.coe_nonneg

private theorem contracts_of_pointwise (hβ : β < 1) (T : (S → ℝ) → S → ℝ)
    (h : ∀ s, LipschitzWith β (fun v ↦ T v s)) : ContractingWith β T := by
  refine ⟨hβ, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  simp only [dist_eq_norm]
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg β.coe_nonneg (norm_nonneg _))]
  intro s
  simpa only [dist_eq_norm, Pi.sub_apply] using (h s).dist_le_mul v w

theorem contracts (hβ : β < 1) : ContractingWith β (bellman M β) :=
  contracts_of_pointwise β hβ _ fun s ↦ (wait_lipschitz M β s).const_max (M.exit s)

theorem policy_contracts (hβ : β < 1) (π : S → Bool) :
    ContractingWith β (policyStep M β π) := by
  apply contracts_of_pointwise β hβ
  intro s
  unfold policyStep
  cases π s
  · exact wait_lipschitz M β s
  · apply LipschitzWith.of_dist_le_mul
    intro v w
    exact (dist_self _).le.trans (mul_nonneg β.coe_nonneg dist_nonneg)

/-- The stationary Bellman value. -/
def valueFunction (hβ : β < 1) : S → ℝ := ContractingWith.fixedPoint _ (contracts M β hβ)

/-- Discounted fixed point of a given rule. -/
def policyValue (hβ : β < 1) (π : S → Bool) : S → ℝ :=
  ContractingWith.fixedPoint _ (policy_contracts M β hβ π)

variable (hβ : β < 1)

theorem fixed : bellman M β (valueFunction M β hβ) = valueFunction M β hβ :=
  (contracts M β hβ).fixedPoint_isFixedPt

theorem policy_fixed (π : S → Bool) :
    policyStep M β π (policyValue M β hβ π) = policyValue M β hβ π :=
  (policy_contracts M β hβ π).fixedPoint_isFixedPt

private theorem le_fixedPoint_of_le_step {T : (S → ℝ) → S → ℝ}
    (hc : ContractingWith β T) (mono : Monotone T) {v : S → ℝ} (start : v ≤ T v) :
    v ≤ hc.fixedPoint := by
  apply ge_of_tendsto (hc.tendsto_iterate_fixedPoint v)
  apply Filter.Eventually.of_forall
  intro n
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact start.trans (mono ih)

private theorem policyValue_le_bellman (π : S → Bool) :
    policyValue M β hβ π ≤ bellman M β (policyValue M β hβ π) := by
  intro s
  exact (congrFun (policy_fixed M β hβ π) s).ge.trans
    (by unfold policyStep bellman; split <;> simp)

theorem policyValue_le_valueFunction (π : S → Bool) :
    policyValue M β hβ π ≤ valueFunction M β hβ := by
  refine le_fixedPoint_of_le_step β (contracts M β hβ) ?_ (policyValue_le_bellman M β hβ π)
  intro f g h s
  exact max_le_max le_rfl (add_le_add_right
    (mul_le_mul_of_nonneg_left ((M.row s).expect_mono f g h) β.coe_nonneg) _)

theorem policyValue_eq_valueFunction_iff_isGreedy (π : S → Bool) :
    policyValue M β hβ π = valueFunction M β hβ ↔ IsGreedy M β π (valueFunction M β hβ) := by
  constructor
  · intro h
    unfold IsGreedy
    rw [fixed, ← h, policy_fixed]
  · intro h
    exact ((policy_contracts M β hβ π).fixedPoint_unique (Eq.trans h (fixed M β hβ))).symm

/-- A rule dominates every stationary alternative from every starting state. -/
def IsOptimal (π : S → Bool) := ∀ σ, policyValue M β hβ σ ≤ policyValue M β hβ π

theorem isOptimal_iff_isGreedy (π : S → Bool) :
    IsOptimal M β hβ π ↔ IsGreedy M β π (valueFunction M β hβ) := by
  rw [← policyValue_eq_valueFunction_iff_isGreedy]
  constructor
  · intro opt
    have he := (policyValue_eq_valueFunction_iff_isGreedy M β hβ _).mpr
      (stopOnTies_isGreedy M β (valueFunction M β hβ))
    exact le_antisymm (policyValue_le_valueFunction M β hβ π) (he.ge.trans (opt _))
  · intro h σ
    exact (policyValue_le_valueFunction M β hβ σ).trans h.ge

/-- Howard improvement for stopping. Evaluating any greedy update delivers at least
the one-step Bellman gain from every starting state, even when actions tie. -/
theorem howard_improvement {π σ : S → Bool} (hg : IsGreedy M β σ (policyValue M β hβ π)) :
    policyValue M β hβ π ≤ bellman M β (policyValue M β hβ π) ∧
      bellman M β (policyValue M β hβ π) ≤ policyValue M β hβ σ := by
  have start := policyValue_le_bellman M β hβ π
  have mono : Monotone (policyStep M β σ) := by
    intro f g h s
    unfold policyStep
    split
    · exact le_rfl
    · exact add_le_add_right
        (mul_le_mul_of_nonneg_left ((M.row s).expect_mono f g h) β.coe_nonneg) _
  have hle := le_fixedPoint_of_le_step β (policy_contracts M β hβ σ) mono
    (start.trans (Eq.ge hg))
  exact ⟨start, (Eq.ge hg).trans ((mono hle).trans (policy_fixed M β hβ σ).le)⟩

/-- A greedy update leaves the value unchanged exactly when the old rule is optimal.
The two rules may still differ on ties. -/
theorem howard_eq_iff_isOptimal {π σ : S → Bool}
    (hg : IsGreedy M β σ (policyValue M β hβ π)) :
    policyValue M β hβ σ = policyValue M β hβ π ↔ IsOptimal M β hβ π := by
  obtain ⟨h₁, h₂⟩ := howard_improvement M β hβ hg
  constructor
  · intro he
    have hv : policyValue M β hβ π = valueFunction M β hβ :=
      (contracts M β hβ).fixedPoint_unique (le_antisymm (h₂.trans he.le) h₁)
    exact fun τ ↦ (policyValue_le_valueFunction M β hβ τ).trans hv.ge
  · exact fun opt ↦ le_antisymm (opt σ) (h₁.trans h₂)

theorem stopOnTies_isOptimal : IsOptimal M β hβ (stopOnTies M β (valueFunction M β hβ)) :=
  (isOptimal_iff_isGreedy M β hβ _).mpr (stopOnTies_isGreedy M β _)

/-- Independent, identically distributed offers and constant waiting income. -/
def iid (d : FinDist S) (c : ℝ) (e : S → ℝ) : Model S :=
  ⟨e, fun _ ↦ c, fun _ ↦ d⟩

/-- When exit values are monotone, every higher offer is also accepted. -/
theorem isUpperSet_stopOnTies [Preorder S] (d : FinDist S) (c : ℝ) {e : S → ℝ}
    (he : Monotone e) (v : S → ℝ) :
    IsUpperSet {s | stopOnTies (iid d c e) β v s = true} := by
  intro i j hij hi
  change decide (c + (β : ℝ) * d.expect v ≤ e i) = true at hi
  change decide (c + (β : ℝ) * d.expect v ≤ e j) = true
  exact decide_eq_true ((of_decide_eq_true hi).trans (he hij))

/-- On a finite chain, a nonempty acceptance region has an attained cutoff. -/
theorem exists_cutoff [LinearOrder S] (d : FinDist S) (c : ℝ) {e : S → ℝ}
    (he : Monotone e) (v : S → ℝ)
    (hne : {s | stopOnTies (iid d c e) β v s = true}.Nonempty) :
    ∃ r, ∀ s, stopOnTies (iid d c e) β v s = true ↔ r ≤ s := by
  let accepted := Finset.univ.filter (fun s ↦ stopOnTies (iid d c e) β v s = true)
  obtain ⟨x, hx⟩ := hne
  have hn : accepted.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  obtain ⟨r, hr, least⟩ := Finset.exists_min_image accepted id hn
  exact ⟨r, fun s ↦ ⟨fun hs ↦ least s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩),
    fun h ↦ isUpperSet_stopOnTies β d c he v h (Finset.mem_filter.mp hr).2⟩⟩

end MathEconLib.DynamicProgramming.OptimalStopping
