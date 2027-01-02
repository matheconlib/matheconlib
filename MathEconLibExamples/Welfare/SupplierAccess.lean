/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Double counting in supplier access restoration

Each buyer needs one supplier and retains an outside option. Two projects restore
access to competing suppliers. Net values are in common monetary units. Suppliers
have no capacity constraints and prices are fixed. Adding two standalone benefit
estimates double counts precisely the smaller positive gain for each buyer.

This is an accounting identity for substitute sources (issue #1267). It need not
apply to complementary inputs or equilibrium prices.
-/

@[expose] public section

namespace MathEconLib.Examples.Welfare.SupplierAccess

/-- Gain from adding one option to the best currently available value. -/
def gain (base offer : ℝ) : ℝ := max base offer - base

/-- At the buyer level, the overstatement is the gain from the weaker offer. -/
theorem overlap (base x y : ℝ) :
    gain base x + gain base y - gain base (max x y) = gain base (min x y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, min_eq_left h, add_sub_cancel_right]
  · rw [max_eq_left h, min_eq_right h, add_sub_cancel_left]

variable {I : Type*} (buyers : Finset I) (base x y : I → ℝ)

/-- Total surplus gain from a project, before project costs. -/
def benefit (offer : I → ℝ) : ℝ := ∑ i ∈ buyers, gain (base i) (offer i)

/-- Aggregate correction for overlapping benefits of substitute suppliers. -/
theorem benefit_overlap :
    benefit buyers base x + benefit buyers base y - benefit buyers base (fun i => max (x i) (y i)) =
      benefit buyers base (fun i => min (x i) (y i)) := by
  unfold benefit
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => overlap _ _ _

/-- Adding the two estimates overstates benefits exactly when at least one buyer
strictly gains from each supplier separately. Indifference creates no overlap. -/
theorem strict_overstatement_iff :
    benefit buyers base (fun i => max (x i) (y i)) <
        benefit buyers base x + benefit buyers base y ↔
      ∃ i ∈ buyers, base i < x i ∧ base i < y i := by
  rw [← sub_pos, benefit_overlap]
  unfold benefit gain
  rw [Finset.sum_pos_iff_of_nonneg (fun i _ => sub_nonneg.mpr (le_max_left _ _))]
  simp only [sub_pos, lt_max_iff, lt_self_iff_false, false_or, lt_min_iff]

/-- If the first project is already funded, this is the exact break-even test
for spending an additional amount on the second. -/
theorem incremental_cost_iff (cost : ℝ) :
    benefit buyers base x + cost ≤ benefit buyers base (fun i => max (x i) (y i)) ↔
      cost ≤ benefit buyers base y - benefit buyers base (fun i => min (x i) (y i)) := by
  rw [← benefit_overlap]
  constructor <;> intro h <;> linarith

end MathEconLib.Examples.Welfare.SupplierAccess
