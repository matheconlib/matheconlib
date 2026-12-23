/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Optimization.QuadraticKnapsack
public import MathEconLibExamples.Optimization.Liquidation

/-!
# Capped liquidation as a constrained program

The three-period liquidation schedule `(1, 2, 2)` is the unique solution of the constrained
program that maximizes the negative temporary-impact cost.
-/

public section

namespace MathEconLib.LiquidationExample

open MathEconLib.Optimization.QuadraticKnapsack

/-- The clipped schedule solves the liquidation program at multiplier `4`. -/
theorem schedule_mem_solutions : schedule ∈ (toConstrainedProgram impact caps 5).solutions := by
  rw [← clipped_four]
  exact clipped_mem_solutions impact_pos caps_nonneg (by norm_num) (clipped_four ▸ sum_schedule)

/-- Every solution of the liquidation program equals the clipped schedule. -/
theorem eq_schedule_of_mem_solutions {v : Fin 3 → ℝ}
    (hv : v ∈ (toConstrainedProgram impact caps 5).solutions) : v = schedule :=
  eq_schedule_of_isOptimal (isOptimal_iff_mem_solutions.mpr hv)

end MathEconLib.LiquidationExample
