/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Optimization.BatchCycle
import Mathlib.Tactic.NormNum

/-!
# Cleaning a batch plant

At half load, cleaning times 4 and 1.5 impose minimum periods 8 and 3.
With setup cost 16 and inventory coefficient 1, the upgrade saves 2 per time unit.
-/

public section

namespace MathEconLibTest.Optimization.BatchCycle

open MathEconLib.Optimization.BatchCycle

private theorem root : Real.sqrt (16 / 1) = 4 := by
  have e : (16 / 1 : ℝ) = 4 ^ 2 := by norm_num
  rw [e, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]

example (t : ℝ) :
    t ∈ ((program 16 1 3).mapObjective Neg.neg).solutions ↔ t = 4 := by
  rw [mem_solutions_iff (K := 16) (h := 1) (a := 3)
    (by norm_num) (by norm_num) (by norm_num)]
  norm_num [period, max_def, show Real.sqrt 16 = 4 by simpa using root]

/-- The plant can afford a recurring fee of at most two. -/
theorem affordable_iff (fee : ℝ) :
    (∃ x : ℝ, 3 ≤ x ∧ cost 16 1 x + fee ≤ cost 16 1 (period 16 1 8)) ↔ fee ≤ 2 := by
  rw [fee_iff (K := 16) (h := 1) (b := 3)
    (by norm_num) (by norm_num) (by norm_num)]
  norm_num [cost, period, max_def, show Real.sqrt 16 = 4 by simpa using root]

example : ¬cost 16 1 (period 16 1 2) < cost 16 1 (period 16 1 4) := by
  rw [savings_iff (K := 16) (h := 1) (b := 2) (a := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num), root]
  exact lt_irrefl _

end MathEconLibTest.Optimization.BatchCycle
