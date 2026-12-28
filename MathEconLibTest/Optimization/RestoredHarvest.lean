/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib

/-!
# RestoredHarvest public API and application
-/

public section

open MathEconLib.Optimization.RestoredHarvest

namespace MathEconLibTest.Optimization.RestoredHarvest

/-- Restoration capacity limits legal catch before the quota binds. -/
theorem catch_cap {x y : ℝ} (hq : x ≤ 10) (hr : 2 * x ≤ y) (hk : y ≤ 6) : x ≤ 3 := by
  have h := harvest_le (d := 2) (by norm_num) hq hr hk
  norm_num at h
  exact h

example : IsGreatest {z : ℝ | ∃ x y : ℝ, 0 ≤ x ∧ x ≤ 10 ∧ 2 * x ≤ y ∧ y ≤ 6 ∧
    5 * x - 2 * y = z} 3 := by
  have h := greatest_full (Q := 10) (K := 6) (d := 2) (c := 2) (v := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show ((5 : ℝ) - 2 * 2) * min 10 (6 / 2) = 3 by norm_num] at h
  exact h

example : IsGreatest {z : ℝ | ∃ x y : ℝ, 0 ≤ x ∧ x ≤ 10 ∧ 2 * x ≤ y ∧ y ≤ 6 ∧
    4 * x - 2 * y = z} 0 :=
  greatest_idle (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example (Q K d c v x y : ℝ) :
    (v - c * d) * min Q (K / d) - (v * x - c * y) =
      (v - c * d) * (min Q (K / d) - x) + c * (y - d * x) :=
  profit_gap Q K d c v x y

end MathEconLibTest.Optimization.RestoredHarvest
