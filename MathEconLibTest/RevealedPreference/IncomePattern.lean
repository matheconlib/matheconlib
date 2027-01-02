/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib.RevealedPreference.WGARP.IncomePattern

/-!
# A missing middle income

At prices within one percent of one, a three-purchase history admits every
unit-price prediction at incomes one and three and none at two.
-/

set_option linter.privateModule false

open MathEconLib.RevealedPreference

#print axioms MathEconLib.RevealedPreference.exists_wgarp_income_pattern

example : ∃ D : Dataset 3 (↥({2} : Finset ℝ) × Fin 3), WGARP D ∧
    (∀ t j, |D.price t j - 1| < 1 / 100) ∧
    ∀ w ∈ ({1, 2, 3} : Finset ℝ), ∀ (x : Bundle 3) (hx : Nonnegative x), ∑ j, x j = w →
      (WGARP (D.withUnitPurchase x hx) ↔ w ≠ 2) := by
  obtain ⟨D, hD, hp, _, H⟩ := exists_wgarp_income_pattern {1, 2, 3} {2}
    (by norm_num) (by simp) (1 / 100) (by norm_num)
  refine ⟨D, hD, hp, ?_⟩
  simpa only [Finset.mem_singleton] using H
