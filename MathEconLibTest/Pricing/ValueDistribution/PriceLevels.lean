/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib.Pricing.ValueDistribution.PriceLevels.LogUniqueness
import MathEconLib.Pricing.ValueDistribution.PriceLevels.PowerMean
import MathEconLib.Pricing.ValueDistribution.PriceLevels.SellerProfit
import MathEconLib.Pricing.ValueDistribution.PriceLevels.Surplus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Price-level guarantees: applications

These checks apply the exact price-level constants to concrete buyers.
-/

open Finset Real
open MathEconLib.Probability MathEconLib.PriceLevels

noncomputable section

namespace PriceLevelsCompatibility

/-- A buyer who values the good at `1`, `2` or `4`, with probabilities `1/2`, `1/4`, `1/4`. -/
def threeLevelBuyer : FinDist (Fin 3) :=
  ⟨![1 / 2, 1 / 4, 1 / 4], fun i ↦ by fin_cases i <;> norm_num, by
    norm_num [Fin.sum_univ_three]⟩

/-- The three values. -/
def threeValues : Fin 3 → ℝ := ![1, 2, 4]

/-- One of the three values, used as a price, earns at least `exp (-2 / 3)` times the geometric
mean. The general guarantee without a count of values is only `exp (-1)`. -/
example : ∃ i, exp (-1 + 1 / (3 : ℕ)) *
    exp (threeLevelBuyer.expect fun i ↦ log (threeValues i)) ≤
      postedRevenue threeLevelBuyer threeValues (threeValues i) := by
  obtain ⟨i, -, h⟩ := exists_price_ge_exp_neg_one_add_inv threeLevelBuyer threeValues
    (fun i _ ↦ by fin_cases i <;> norm_num [threeValues]) (n := 3) (by norm_num)
    (Finset.card_image_le.trans ((Finset.card_le_univ _).trans_eq (Fintype.card_fin 3)))
  exact ⟨i, h⟩

/-- Two levels: the exact gap is `exp (-1)`. -/
example : logGap 1 = exp (-1) := by
  rw [logGap_succ, logGap_zero, zero_sub]

/-- Two levels: the attaining buyer has values `1` and `exp 1`. -/
example : levelValue logRatio 1 = ![1, exp 1] := by
  funext i
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · simp
  · rw [levelValue_succ, levelValue_level_zero, mul_one, logRatio, logGap_zero, sub_zero]
    simp [Fin.fin_one_eq_zero i]

/-- Two levels: a buyer with two positive values against whom no price earns more than `1` has
expected square-root value at most `5 / 4`. -/
example : powerGap (1 / 2) 1 = 5 / 4 := by
  rw [powerGap_half_succ, powerGap_zero]
  norm_num

/-- Two values in `[1, 4]`: the full surplus is at most `7 / 4` times revenue. -/
example : 1 + surplusExcess 1 (4 : ℝ)⁻¹ = 7 / 4 := by
  simp only [surplusExcess, Nat.cast_one, inv_one, rpow_one]
  norm_num

/-- One value: posting it extracts the whole geometric mean. -/
example : exp (-logGap 0) = 1 := by simp

end PriceLevelsCompatibility
