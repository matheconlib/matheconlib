/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib

/-!
# TransitionBudget public API and application
-/

public section

open QuadraticKnapsack MathEconLib.Optimization.TransitionBudget

namespace MathEconLibTest.Optimization.TransitionBudget

/-- At budget four, restoration has requirement four and relief has requirement one.
Outside investment earns two. The last dollar goes outside, with relief at its entry price. -/
def target (i : Bool) : ℝ := if i then 4 else 1

theorem mix : Clears (fun _ ↦ 1) target 2 4 1 1 := by
  norm_num [Clears, spend, Fintype.sum_bool, clipped, target]

example : IsGreatest (values (fun _ ↦ 1) target 2 4) 0 := by
  have h := greatest (fun _ ↦ by norm_num) (fun i ↦ by cases i <;> norm_num [target])
    (by norm_num) mix
  norm_num [cost, Fintype.sum_bool, clipped, target] at h
  exact h

example {ι : Type*} [Fintype ι] {η c : ι → ℝ} {r B : ℝ}
    (hη : ∀ i, 0 < η i) (hc : ∀ i, 0 ≤ c i) (hr : 0 ≤ r) (hB : 0 ≤ B) :
    ∃ μ z, Clears η c r B μ z := exists_clearing hη hc hr hB

example (w x r : ℝ) :
    r ≤ w * x ^ 2 - w * (x - 1) ^ 2 ↔ r ≤ w * (2 * x - 1) :=
  dollar_iff w x r

example : 2 * (1 : ℝ) * clipped (fun _ : Bool ↦ 1) target 1 true = 2 * 1 := by
  apply (marginal_price (η := fun _ : Bool ↦ 1) (fun _ ↦ by norm_num) target 1 true).2
  norm_num [target, clipped]

end MathEconLibTest.Optimization.TransitionBudget
