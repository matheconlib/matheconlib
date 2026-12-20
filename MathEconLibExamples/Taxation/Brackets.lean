/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import MathEconLib.Taxation.Brackets

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# A three-bracket schedule

`threeBrackets` has thresholds `1` and `3` and marginal rates `0`, `1/5` and `2/5`. A couple with
incomes `1/2` and `7/2` pays `3/5` when taxed separately; equal sharing, `2` each, gives `2/5`, and
taxing the combined income `4` once gives `4/5`, so both splitting inequalities are strict
(`threeBrackets_equal_split_lt`, `threeBrackets_split_lt_joint`). The general statements are weak
inequalities: with a flat rate (`flatBrackets`, no threshold) every split pays the same
(`flatBrackets_tax_add`). At the threshold `3` the left and right marginal rates differ: the unit
below it is taxed `1/5`, the unit above it `2/5`, and as one-sided derivatives the left rate is
`1/5` and the right rate `2/5` (`threeBrackets_hasDerivWithinAt_Iic_three`,
`threeBrackets_hasDerivWithinAt_Ici_three`); inside the middle bracket, at `2`, the derivative is
`1/5` (`threeBrackets_hasDerivAt_two`). The rates are below `1`, so net income is
strictly increasing (`strictMono_netIncome_threeBrackets`). A threshold need not be a kink:
`equalRateBrackets` has the rate `1/5` on both sides of its threshold `3`, and the tax is
differentiable there (`equalRateBrackets_hasDerivAt_three`).

In `threeBrackets`, the average rate at income `3` is `2/15`, at most the right marginal
rate `2/5` (`threeBrackets_averageRate_three_le`).
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.Taxation.Brackets

open Set MathEconLib.Taxation

/-- Thresholds `1, 3`; rates `0, 1/5, 2/5`. -/
def threeBrackets : Brackets 2 where
  threshold := ![1, 3]
  rate := ![0, 1 / 5, 2 / 5]
  threshold_pos j := by fin_cases j <;> norm_num
  threshold_strictMono := Fin.strictMono_iff_lt_succ.2 fun i ↦ by fin_cases i; norm_num

theorem threeBrackets_tax (x : ℝ) :
    threeBrackets.tax x = 1 / 5 * max (x - 1) 0 + 1 / 5 * max (x - 3) 0 := by
  norm_num [Brackets.tax, threeBrackets, Fin.sum_univ_two]

theorem monotone_threeBrackets_rate : Monotone threeBrackets.rate :=
  Fin.monotone_iff_le_succ.2 fun i ↦ by fin_cases i <;> norm_num [threeBrackets]

theorem threeBrackets_tax_zero : threeBrackets.tax 0 = 0 :=
  threeBrackets.tax_zero

theorem threeBrackets_tax_half : threeBrackets.tax (1 / 2) = 0 := by
  rw [threeBrackets_tax]; norm_num [max_def]

theorem threeBrackets_tax_seven_halves : threeBrackets.tax (7 / 2) = 3 / 5 := by
  rw [threeBrackets_tax]; norm_num [max_def]

theorem threeBrackets_tax_two : threeBrackets.tax 2 = 1 / 5 := by
  rw [threeBrackets_tax]; norm_num [max_def]

theorem threeBrackets_tax_three : threeBrackets.tax 3 = 2 / 5 := by
  rw [threeBrackets_tax]; norm_num [max_def]

theorem threeBrackets_tax_four : threeBrackets.tax 4 = 4 / 5 := by
  rw [threeBrackets_tax]; norm_num [max_def]

/-- Between the thresholds `1` and `3`, tax rises at exactly the middle rate `1/5`. -/
theorem threeBrackets_tax_sub_tax_middle {x y : ℝ} (h1 : 1 ≤ x) (hxy : x ≤ y) (h3 : y ≤ 3) :
    threeBrackets.tax y - threeBrackets.tax x = 1 / 5 * (y - x) := by
  rw [threeBrackets.tax_sub_tax_eq_rate_mul 1 hxy
    (fun i hi ↦ by fin_cases i <;> simp_all [threeBrackets])
    (fun i hi ↦ by fin_cases i <;> simp_all [threeBrackets])]
  norm_num [threeBrackets]

/-- At the threshold `3`, the unit below is taxed `1/5` and the unit above `2/5`. -/
theorem threeBrackets_threshold_increments :
    threeBrackets.tax 3 - threeBrackets.tax 2 = 1 / 5 ∧
      threeBrackets.tax 4 - threeBrackets.tax 3 = 2 / 5 := by
  norm_num [threeBrackets_tax_two, threeBrackets_tax_three, threeBrackets_tax_four]

/-- Inside the middle bracket, at `2`, the marginal rate `1/5` is the derivative of the tax. -/
theorem threeBrackets_hasDerivAt_two : HasDerivAt threeBrackets.tax (1 / 5) 2 := by
  have h := threeBrackets.hasDerivAt_tax 1 (x := 2)
    (fun i hi ↦ by fin_cases i <;> simp_all [threeBrackets])
    (fun i hi ↦ by (fin_cases i <;> simp_all [threeBrackets]); norm_num)
  have e : threeBrackets.rate 1 = 1 / 5 := by rfl
  rwa [e] at h

/-- At the threshold `3`, the left marginal rate is `1/5`. -/
theorem threeBrackets_hasDerivWithinAt_Iic_three :
    HasDerivWithinAt threeBrackets.tax (1 / 5) (Iic 3) 3 := by
  have h := threeBrackets.hasDerivWithinAt_tax_Iic 1
  have e₁ : threeBrackets.threshold 1 = 3 := by rfl
  have e₂ : threeBrackets.rate (Fin.castSucc 1) = 1 / 5 := by
    rfl
  rwa [e₁, e₂] at h

/-- At the threshold `3`, the right marginal rate is `2/5`. -/
theorem threeBrackets_hasDerivWithinAt_Ici_three :
    HasDerivWithinAt threeBrackets.tax (2 / 5) (Ici 3) 3 := by
  have h := threeBrackets.hasDerivWithinAt_tax_Ici 1
  have e₁ : threeBrackets.threshold 1 = 3 := by rfl
  have e₂ : threeBrackets.rate (Fin.succ 1) = 2 / 5 := by rfl
  rwa [e₁, e₂] at h

/-- One threshold, `3`, with the rate `1/5` on both sides. -/
def equalRateBrackets : Brackets 1 where
  threshold _ := 3
  rate _ := 1 / 5
  threshold_pos _ := by norm_num
  threshold_strictMono := Subsingleton.strictMono _

/-- The threshold `3` separates equal rates, so the tax is differentiable there. -/
theorem equalRateBrackets_hasDerivAt_three : HasDerivAt equalRateBrackets.tax (1 / 5) 3 :=
  equalRateBrackets.hasDerivAt_tax_threshold 0 rfl

/-- At income `3`, the average tax rate is at most the right marginal rate `2/5`. -/
theorem threeBrackets_averageRate_three_le : averageRate threeBrackets.tax 3 ≤ 2 / 5 :=
  threeBrackets.averageRate_tax_threshold_le_rate_succ monotone_threeBrackets_rate 1

/-- Equal sharing pays strictly less than the unequal split `1/2, 7/2`. -/
theorem threeBrackets_equal_split_lt :
    2 * threeBrackets.tax ((1 / 2 + 7 / 2) / 2) <
      threeBrackets.tax (1 / 2) + threeBrackets.tax (7 / 2) := by
  rw [show ((1 : ℝ) / 2 + 7 / 2) / 2 = 2 by norm_num, threeBrackets_tax_two,
    threeBrackets_tax_half, threeBrackets_tax_seven_halves]
  norm_num

/-- The unequal split pays strictly less than taxing the combined income once. -/
theorem threeBrackets_split_lt_joint :
    threeBrackets.tax (1 / 2) + threeBrackets.tax (7 / 2) < threeBrackets.tax (1 / 2 + 7 / 2) := by
  rw [show (1 : ℝ) / 2 + 7 / 2 = 4 by norm_num, threeBrackets_tax_four,
    threeBrackets_tax_half, threeBrackets_tax_seven_halves]
  norm_num

/-- The general splitting theorems, applied to the schedule. -/
theorem threeBrackets_splitting {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * threeBrackets.tax ((a + b) / 2) ≤ threeBrackets.tax a + threeBrackets.tax b ∧
      threeBrackets.tax a + threeBrackets.tax b ≤ threeBrackets.tax (a + b) :=
  ⟨two_mul_tax_half_le (threeBrackets.convexOn_tax monotone_threeBrackets_rate) ha hb,
    tax_add_tax_le (monotoneOn_averageRate (threeBrackets.convexOn_tax
      monotone_threeBrackets_rate) threeBrackets.tax_zero) threeBrackets.tax_zero ha hb⟩

theorem strictMono_netIncome_threeBrackets : StrictMono (netIncome threeBrackets.tax) :=
  threeBrackets.strictMono_netIncome fun j ↦ by fin_cases j <;> norm_num [threeBrackets]

/-- A flat rate `1/5`: no threshold. -/
def flatBrackets : Brackets 0 where
  threshold := Fin.elim0
  rate _ := 1 / 5
  threshold_pos j := j.elim0
  threshold_strictMono a := a.elim0

theorem flatBrackets_tax (x : ℝ) : flatBrackets.tax x = 1 / 5 * x := by
  simp [Brackets.tax, flatBrackets]

/-- Under a flat rate, every split pays the same. -/
theorem flatBrackets_tax_add (a b : ℝ) :
    flatBrackets.tax a + flatBrackets.tax b = flatBrackets.tax (a + b) := by
  simp only [flatBrackets_tax]; ring

end MathEconLibExamples.Taxation.Brackets
