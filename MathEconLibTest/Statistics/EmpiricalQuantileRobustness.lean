/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib

/-! # A tied empirical median with one corrupted score -/

open MathEconLib MathEconLib.Statistics.Quantile

namespace EmpiricalQuantileRobustnessTest

private def tied : Fin 3 → ℝ := fun _ ↦ 2

private def corrupted : Fin 3 → ℝ := fun i ↦ if i = 2 then 100 else 2

example : empiricalCutoff corrupted (1 / 2) = 2 := by
  classical
  have herrors :
      (Finset.univ.filter (fun i ↦ (0 : ℝ) < |tied i - corrupted i|)).card ≤ 1 := by
    calc
      _ ≤ ({2} : Finset (Fin 3)).card := by
        apply Finset.card_le_card
        intro i hi
        rw [Finset.mem_singleton]
        by_contra h
        simp [tied, corrupted, h] at hi
      _ = 1 := Finset.card_singleton _
  have hconst (j : Fin 3) : orderStatistics tied j = 2 := by
    obtain ⟨i, hi⟩ := orderStatistics_mem_range tied j
    exact hi.symm
  have hrank : (1 : Fin 3).val + 1 = ⌈(1 / 2 : ℝ) * (3 : ℕ)⌉₊ := by
    symm
    exact (Nat.ceil_eq_iff (by decide : (2 : ℕ) ≠ 0)).2 (by norm_num)
  rw [empiricalCutoff_eq_orderStatistics (Equiv.refl _) corrupted (1 : Fin 3) hrank]
  change orderStatistics corrupted (1 : Fin 3) = 2
  apply le_antisymm
  · simpa only [hconst, add_zero] using orderStatistics_le_add_of_card_errors_le
      (i := (1 : Fin 3)) (j := (2 : Fin 3)) herrors (by decide)
  · simpa only [hconst, sub_zero] using sub_le_orderStatistics_of_card_errors_le
      (i := (0 : Fin 3)) (j := (1 : Fin 3)) herrors (by decide)

end EmpiricalQuantileRobustnessTest
