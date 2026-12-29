/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib.RevealedPreference.WGARP.PricePattern

/-!
# Spending the entire budget on a fourth good

When the fourth price is seven, buying only good four is possible at income seven
and impossible at fourteen in the same history.
-/

set_option linter.privateModule false

open MathEconLib.RevealedPreference

#print axioms MathEconLib.RevealedPreference.exists_wgarp_withPurchase_of_le_two
#print axioms MathEconLib.RevealedPreference.exists_wgarp_income_pattern_at_prices
#print axioms MathEconLib.RevealedPreference.wgarp_income_patterns_iff

example (p : Bundle 4) (hp : ∀ i, 0 < p i) (h : p 3 = 7) :
    ∃ D : Dataset 4 (↥({14} : Finset ℝ) × Fin 3), WGARP D ∧
      ∀ (x : Bundle 4) (hx : Nonnegative x), (∀ i, i ≠ 3 → x i = 0) →
        (x 3 = 1 → WGARP (D.withPurchase p hp x hx)) ∧
        (x 3 = 2 → ¬ WGARP (D.withPurchase p hp x hx)) := by
  obtain ⟨D, hD, _, _, H⟩ := exists_wgarp_income_pattern_at_prices (by decide : 3 ≤ 4)
    p hp {7, 14} {14} (by norm_num) (by simp) (1 / 100) (by norm_num)
  refine ⟨D, hD, ?_⟩
  intro x hx onlyFourth
  have e : dot p x = 7 * x 3 := by
    unfold dot dotProduct
    rw [Finset.sum_eq_single_of_mem 3 (Finset.mem_univ _), h]
    intro i _ hi
    rw [onlyFourth i hi, mul_zero]
  constructor
  · intro a
    exact (H 7 (by simp) x hx (by rw [e, a, mul_one])).mpr (by norm_num)
  · intro a ok
    exact (H 14 (by simp) x hx (by rw [e, a]; norm_num)).mp ok (by simp)
