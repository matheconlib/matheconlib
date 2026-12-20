/-
Copyright (c) 2026 Robert Kirkby, Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby, Sven Benson
-/
module

public import MathEconLib.Choice.Maximizers
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Topology.MetricSpace.Contracting
import MathEconLib.ForMathlib.Order.LipschitzSupremum
import Mathlib.Tactic.Linarith

/-!
# Finite-state deterministic Bellman operators

A finite-state, finite-menu adaptation of Robert Kirkby's
[LeanEconomics Blackwell contraction](https://github.com/LeanEconomics/LeanEconomics/blob/75806a31efa54219defb2a5f3ad154f54ec7784a/LeanEconomics/DynamicProgramming/Blackwell.lean#L79-L148)
(`Blackwell.contractingWith`, `Blackwell.norm_iterate_sub_valueFunction_le`) and
[Bellman operator](https://github.com/LeanEconomics/LeanEconomics/blob/75806a31efa54219defb2a5f3ad154f54ec7784a/LeanEconomics/DynamicProgramming/Bellman.lean#L153-L189)
(`DynamicProgram.blackwell`, `exists_optimal_action`) and
[`bellman_valueFunction`](https://github.com/LeanEconomics/LeanEconomics/blob/75806a31efa54219defb2a5f3ad154f54ec7784a/LeanEconomics/DynamicProgramming/Bellman.lean#L270-L280).
We use the shared finite choice API and Mathlib's sup norm and contraction theorem,
rather than porting the continuous-state/hemicontinuity infrastructure.
The fixed point is a Bellman solution; full infinite-horizon policy verification
is intentionally outside this first contribution (MathEconLib issue #459).

## References

* Richard Bellman (1957), *Dynamic Programming*, Princeton University Press.
  <https://press.princeton.edu/books/paperback/9780691146683/dynamic-programming>.
* David Blackwell (1965), *Discounted Dynamic Programming*, Annals of Mathematical
  Statistics 36(1), 226–235. <https://doi.org/10.1214/aoms/1177700285>.
* Robert Kirkby (2026), LeanEconomics, Apache-2.0, pinned declarations above.
  This adaptation uses Mathlib's existing `ContractingWith` fixed-point machinery;
  the pointwise comparison is specialized to finite feasible menus and does not
  port the upstream bounded-continuous-function `Blackwell` predicate.
-/

@[expose] public section

namespace MathEconLib.DynamicProgramming

open Preferences Function Filter NNReal
open scoped Topology

/-- A deterministic decision problem with a finite nonempty feasible menu at each state.
Rewards and transitions at infeasible actions do not enter the Bellman operator.
Discount restrictions are theorem hypotheses, not part of the raw decision data. -/
structure FiniteDecisionProblem (S A : Type*) where
  /-- The finite menu of actions available in each state. -/
  feasible : S → Finset A
  feasible_nonempty : ∀ s, (feasible s).Nonempty
  /-- The immediate reward for taking an action in a state. -/
  reward : S → A → ℝ
  /-- The next state after taking an action in the current state. -/
  transition : S → A → S

namespace FiniteDecisionProblem

variable {S A : Type*} (D : FiniteDecisionProblem S A)

/-- Immediate reward plus discounted continuation value. -/
def objective (β : ℝ≥0) (v : S → ℝ) (s : S) (a : A) : ℝ :=
  D.reward s a + (β : ℝ) * v (D.transition s a)

/-- The shared choice API supplies an attaining feasible action, including ties. -/
theorem exists_maximizer (β : ℝ≥0) (v : S → ℝ) (s : S) :
    ∃ a ∈ D.feasible s, ∀ b ∈ D.feasible s, D.objective β v s b ≤ D.objective β v s a := by
  classical
  have h := Choice.maximizers_nonempty_of_finite
    (CompletePreference.ofUtility (D.objective β v s))
    (D.feasible s).finite_toSet (show (↑(D.feasible s) : Set A).Nonempty from
      D.feasible_nonempty s)
  obtain ⟨a, ha⟩ := h
  have ha' := (Choice.mem_maximizers_ofUtility (D.objective β v s)).1
    (show a ∈ Choice.maximizers (Preference.ofUtility (D.objective β v s))
      (↑(D.feasible s) : Set A) from ha)
  exact ⟨a, ha'.1, ha'.2⟩

/-- The maximum feasible one-period objective. Only its value is selected:
the operator does not commit to a tie-breaking policy. -/
noncomputable def bellman (β : ℝ≥0) (v : S → ℝ) : S → ℝ :=
  fun s => D.objective β v s (D.exists_maximizer β v s).choose

theorem exists_bellman_eq (β : ℝ≥0) (v : S → ℝ) (s : S) :
    ∃ a ∈ D.feasible s, D.bellman β v s = D.objective β v s a :=
  ⟨_, (D.exists_maximizer β v s).choose_spec.1, rfl⟩

theorem objective_le_bellman (β : ℝ≥0) (v : S → ℝ) (s : S) {a : A}
    (ha : a ∈ D.feasible s) : D.objective β v s a ≤ D.bellman β v s :=
  (D.exists_maximizer β v s).choose_spec.2 a ha

/-- A feasible maximizing action characterizes the Bellman value without revealing the choice. -/
theorem bellman_eq_of_isMax (β : ℝ≥0) (v : S → ℝ) (s : S) {a : A}
    (ha : a ∈ D.feasible s)
    (hmax : ∀ b ∈ D.feasible s, D.objective β v s b ≤ D.objective β v s a) :
    D.bellman β v s = D.objective β v s a := by
  obtain ⟨b, hb, heq⟩ := D.exists_bellman_eq β v s
  refine le_antisymm ?_ (D.objective_le_bellman β v s ha)
  rw [heq]
  exact hmax b hb

private theorem bellman_eq_sSup (β : ℝ≥0) (v : S → ℝ) (s : S) :
    D.bellman β v s = sSup (D.objective β v s '' (↑(D.feasible s) : Set A)) := by
  symm
  apply IsGreatest.csSup_eq
  obtain ⟨a, ha, heq⟩ := D.exists_bellman_eq β v s
  refine ⟨⟨a, ha, heq.symm⟩, ?_⟩
  rintro _ ⟨b, hb, rfl⟩
  exact D.objective_le_bellman β v s hb

section FiniteState

variable [Fintype S]

/-- Finite-state Bellman comparison in the existing sup norm. -/
theorem norm_bellman_sub_le (β : ℝ≥0) (v w : S → ℝ) :
    ‖D.bellman β v - D.bellman β w‖ ≤ (β : ℝ) * ‖v - w‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg β.coe_nonneg (norm_nonneg _))]
  intro s
  change ‖D.bellman β v s - D.bellman β w s‖ ≤ _
  rw [Real.norm_eq_abs, D.bellman_eq_sSup, D.bellman_eq_sSup]
  refine abs_sSup_image_sub_le _ (D.feasible_nonempty s) _ _ _ ?_
  intro a _
  have h := norm_le_pi_norm (v - w) (D.transition s a)
  rw [Pi.sub_apply, Real.norm_eq_abs] at h
  simpa only [objective, add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
    abs_of_nonneg β.coe_nonneg] using mul_le_mul_of_nonneg_left h β.coe_nonneg

/-- The Bellman operator contracts for a nonnegative discount strictly below one. -/
theorem bellman_contractingWith (β : ℝ≥0) (hβ : β < 1) :
    ContractingWith β (D.bellman β) :=
  ⟨hβ, LipschitzWith.of_dist_le_mul fun v w => by
    simpa only [dist_eq_norm] using D.norm_bellman_sub_le β v w⟩

/-- The unique fixed point of the discounted finite-state Bellman operator. -/
noncomputable def valueFunction (β : ℝ≥0) (hβ : β < 1) : S → ℝ :=
  ContractingWith.fixedPoint (D.bellman β) (D.bellman_contractingWith β hβ)

theorem bellman_valueFunction (β : ℝ≥0) (hβ : β < 1) :
    D.bellman β (D.valueFunction β hβ) = D.valueFunction β hβ :=
  (D.bellman_contractingWith β hβ).fixedPoint_isFixedPt

theorem eq_valueFunction (β : ℝ≥0) (hβ : β < 1) {v : S → ℝ}
    (hv : D.bellman β v = v) : v = D.valueFunction β hβ :=
  (D.bellman_contractingWith β hβ).fixedPoint_unique hv

/-- A Bellman residual certifies the sup-norm distance to the fixed point. -/
theorem norm_sub_valueFunction_le (β : ℝ≥0) (hβ : β < 1) (v : S → ℝ) :
    ‖v - D.valueFunction β hβ‖ ≤ ‖v - D.bellman β v‖ / (1 - (β : ℝ)) := by
  simpa only [dist_eq_norm, valueFunction] using
    (D.bellman_contractingWith β hβ).dist_fixedPoint_le v

/-- A priori geometric error bound for value iteration, in the existing finite-state sup norm. -/
theorem norm_iterate_sub_valueFunction_le (β : ℝ≥0) (hβ : β < 1)
    (v : S → ℝ) (n : ℕ) :
    ‖(D.bellman β)^[n] v - D.valueFunction β hβ‖ ≤
      ‖v - D.bellman β v‖ * (β : ℝ) ^ n / (1 - (β : ℝ)) := by
  simpa only [dist_eq_norm, valueFunction] using
    (D.bellman_contractingWith β hβ).apriori_dist_iterate_fixedPoint_le v n

/-- Value iteration converges from every finite-state initial value function. -/
theorem tendsto_iterate_valueFunction (β : ℝ≥0) (hβ : β < 1) (v : S → ℝ) :
    Filter.Tendsto (fun n : ℕ => (D.bellman β)^[n] v) Filter.atTop
      (nhds (D.valueFunction β hβ)) :=
  (D.bellman_contractingWith β hβ).tendsto_iterate_fixedPoint v

end FiniteState
end FiniteDecisionProblem
end MathEconLib.DynamicProgramming
