/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Transportation.Freight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Port handling disruptions

Model a reduction in handling capacity on individual lanes. Orders and dispatches are
fixed. If rerouting remains feasible, value lost capacity at pre- and post-outage rents.
A shared terminal quota across lanes is outside this example.

See Boyd and Vandenberghe, *Convex Optimization*, §5.6, (5.57), for global sensitivity.
Here the endpoint certificates are supplied explicitly.
-/

@[expose] public section

namespace MathEconLibExamples.Freight

variable {I J : Type*} [Fintype I] [Fintype J]
  {s : I → ℝ} {d : J → ℝ} {k k' x y c r r' : I → J → ℝ}
  {u u' : I → ℝ} {v v' : J → ℝ}

/-- Too little inbound capacity at even one destination rules out all rerouting plans. -/
theorem infeasible_of_inbound_shortfall (j : J) (h : ∑ i, k i j < d j) :
    feasible s d k = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ h.not_ge ?_
  rw [← hz.2.1 j]
  exact Finset.sum_le_sum fun i _ ↦ (hz.2.2 i j).2

/-- Old and new rents bracket the change in optimal cost. The inequality also
allows simultaneous capacity gains on fallback routes. -/
theorem loss_bounds (a : Certificate c k x r u v) (b : Certificate c k' y r' u' v')
    (hx : x ∈ feasible s d k) (hy : y ∈ feasible s d k') :
    bill r (fun i j ↦ k i j - k' i j) ≤ bill c y - bill c x ∧
    bill c y - bill c x ≤ bill r' (fun i j ↦ k i j - k' i j) := by
  refine ⟨?_, b.savings_le hy hx⟩
  have h := neg_le_neg (a.savings_le hx hy)
  simpa only [bill, ← Finset.sum_neg_distrib, ← mul_neg, neg_sub] using h

/-- Agreement on the value of the lost capacity suffices, even if rents differ. -/
theorem loss_eq_of_equal_valuation (a : Certificate c k x r u v)
    (b : Certificate c k' y r' u' v') (hx : x ∈ feasible s d k) (hy : y ∈ feasible s d k')
    (h : bill r (fun i j ↦ k i j - k' i j) = bill r' (fun i j ↦ k i j - k' i j)) :
    bill c y - bill c x = bill r (fun i j ↦ k i j - k' i j) := by
  obtain ⟨lo, hi⟩ := loss_bounds a b hx hy
  exact le_antisymm (hi.trans_eq h.symm) lo

namespace TwoDepots

/-- With two units of local capacity and only one unit of orders, all old rents
can be zero. Complete closure still raises the minimum bill by ten. -/
theorem closure_loss :
    Certificate rate (capacity 2) (plan 1) (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) ∧
    plan 1 ∈ feasible (fun _ ↦ 1) (fun _ ↦ 1) (capacity 2) ∧
    plan 0 ∈ feasible (fun _ ↦ 1) (fun _ ↦ 1) (capacity 0) ∧
    bill rate (plan 0) - bill rate (plan 1) = 10 ∧
    ∀ z ∈ feasible (fun _ ↦ 1) (fun _ ↦ 1) (capacity 0),
      10 ≤ bill rate z - bill rate (plan 1) := by
  obtain ⟨hz, hmin⟩ := optimal (t := 0) le_rfl zero_le_one
  have hcost := (sharp_savings (t := 1) zero_le_one le_rfl).2.1
  rw [mul_one] at hcost
  refine ⟨?_, ?_, hz, hcost, ?_⟩
  · constructor <;> intro i j <;> cases i <;> cases j <;> norm_num [rate, plan]
  · have hx := (sharp_savings (t := 1) zero_le_one le_rfl).1
    refine ⟨hx.1, hx.2.1, fun i j ↦ ?_⟩
    cases i <;> cases j <;> norm_num [plan, capacity]
  · intro z hz'
    have h : -bill rate z ≤ -bill rate (plan 0) := hmin hz'
    linarith

end TwoDepots

end MathEconLibExamples.Freight
