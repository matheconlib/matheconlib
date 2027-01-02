/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import MathEconLib.Taxation.Brackets
public import MathEconLib.Taxation.WagesDividends

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Wages or dividends: flat rates and a kinked schedule

A profit of `10`, a payroll rate of `1/4`, a dividend rate of `1/5` and a corporate rate of `1/2`.
One unit of profit paid as dividends leaves `(1 - 1/5) * (1 - 1/2) = 2/5`; paid as wages it buys
`1 / (1 + 1/4) = 4/5` of wage, so the comparison is between `1 - t` and
`(1 + 1/4) * (1 - 1/5) * (1 - 1/2) = 1/2`. All wages means `w = 10 / (1 + 1/4) = 8`.

* Personal rate `2/5`: `3/5 > 1/2`, the only choice is all wages, `w = 8`, with net income
  `24/5` against `4` for all dividends (`wagesChoice`, `wages_netIncome`).
* Personal rate `3/5`: `2/5 < 1/2`, the only choice is all dividends, `w = 0`, with net income
  `4` against `16/5` for all wages (`dividendsChoice`, `dividends_netIncome`).
* Personal rate `1/2`: the rates tie and every funded wage in `[0, 8]` is chosen
  (`tieChoice`); all wages and all dividends both give `4` (`tie_netIncome`).

## A kinked personal schedule

Same firm and dividend side, with a personal bracket schedule taxing wages at `1/5` up to `4` and
`3/5` above (`kinkSchedule`). The marginal net wage is `4/5` below the threshold and `2/5` above
it, on either side of the dividend side `1/2`, so the only choice is the kink, `w = 4`
(`kinkChoice_eq`), with net income `26/5` against `4` for all dividends and `24/5` for all wages
(`kink_netIncome`). There the tax has no derivative, and the one-sided conditions hold strictly:
`1/2 ≤ 4/5` from the left and `2/5 ≤ 1/2` from the right (`kink_left_condition`,
`kink_right_condition`).

## A plateau between two kinks

Profit `8`, no payroll or dividend rate, a personal schedule taxing wages at `1/2` above `2`
(`plateauPersonal`) and a corporate schedule taxing profit at `1/2` above `4`
(`plateauCorporate`), a threshold reached at the wage `8 - 4 = 4`. Net income is affine between
the wages `0`, `2`, `4`, `8`, where it is `6`, `7`, `7`, `5` (`plateau_netIncome`). The two kinks
tie, and the choice is the whole interval `[2, 4]`, not the two kinks alone (`plateauChoice_eq`).
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.Taxation.WagesDividends

open Set MathEconLib.Taxation

/-- The owner's choice with personal rate `t`, corporate rate `1/2`, profit `10`, payroll rate
`1/4` and dividend rate `1/5`. -/
def flatChoice (t : ℝ) : Set ℝ :=
  ownerChoice (fun x ↦ t * x) (fun y ↦ 1 / 2 * y) 10 (1 / 4) (1 / 5)

/-- The owner's net income in the same setting. -/
def flatNetIncome (t w : ℝ) : ℝ :=
  ownerNetIncome (fun x ↦ t * x) (fun y ↦ 1 / 2 * y) 10 (1 / 4) (1 / 5) w

theorem fundedWages_eq : fundedWages 10 (1 / 4) = Icc 0 8 := by
  rw [fundedWages_eq_Icc (by norm_num)]
  norm_num

theorem wagesChoice : flatChoice (2 / 5) = {8} := by
  have h := ownerChoice_flat_of_lt (t := 2 / 5) (p := 10) (c := 1 / 4) (δ := 1 / 5)
    (κ := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  rw [flatChoice, h]
  norm_num

theorem wages_netIncome : flatNetIncome (2 / 5) 8 = 24 / 5 ∧ flatNetIncome (2 / 5) 0 = 4 := by
  norm_num [flatNetIncome, ownerNetIncome, netIncome, remainingProfit]

theorem dividendsChoice : flatChoice (3 / 5) = {0} := by
  have h := ownerChoice_flat_of_gt (t := 3 / 5) (p := 10) (c := 1 / 4) (δ := 1 / 5)
    (κ := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  rw [flatChoice, h]

theorem dividends_netIncome :
    flatNetIncome (3 / 5) 0 = 4 ∧ flatNetIncome (3 / 5) 8 = 16 / 5 := by
  norm_num [flatNetIncome, ownerNetIncome, netIncome, remainingProfit]

theorem tieChoice : flatChoice (1 / 2) = Icc 0 8 := by
  have h := ownerChoice_flat_of_eq (t := 1 / 2) (p := 10) (c := 1 / 4) (δ := 1 / 5)
    (κ := 1 / 2) (by norm_num)
  rw [flatChoice, h, fundedWages_eq]

theorem tie_netIncome : flatNetIncome (1 / 2) 0 = 4 ∧ flatNetIncome (1 / 2) 8 = 4 := by
  norm_num [flatNetIncome, ownerNetIncome, netIncome, remainingProfit]

/-- A personal schedule with one threshold at `4`: rate `1/5` below it, `3/5` above. -/
def kinkSchedule : Brackets 1 where
  threshold := ![4]
  rate := ![1 / 5, 3 / 5]
  threshold_pos j := by fin_cases j; norm_num
  threshold_strictMono i j hij := absurd hij (by rw [Subsingleton.elim i j]; exact lt_irrefl _)

theorem kinkSchedule_tax (x : ℝ) : kinkSchedule.tax x = 1 / 5 * x + 2 / 5 * max (x - 4) 0 := by
  norm_num [Brackets.tax, kinkSchedule, Fin.sum_univ_one]

/-- The owner's choice under the kinked personal schedule. -/
def kinkChoice : Set ℝ :=
  ownerChoice kinkSchedule.tax (fun y ↦ 1 / 2 * y) 10 (1 / 4) (1 / 5)

/-- The owner's net income under the kinked personal schedule. -/
def kinkNetIncome (w : ℝ) : ℝ :=
  ownerNetIncome kinkSchedule.tax (fun y ↦ 1 / 2 * y) 10 (1 / 4) (1 / 5) w

theorem kinkNetIncome_eq (w : ℝ) :
    kinkNetIncome w = 4 + 3 / 10 * w - 2 / 5 * max (w - 4) 0 := by
  simp only [kinkNetIncome, ownerNetIncome, netIncome, kinkSchedule_tax, remainingProfit]
  ring

theorem kinkChoice_eq : kinkChoice = {4} := by
  have hm4 : max ((4 : ℝ) - 4) 0 = 0 := by norm_num
  have hN : ownerNetIncome kinkSchedule.tax (fun y ↦ 1 / 2 * y) 10 (1 / 4) (1 / 5) =
      kinkNetIncome := rfl
  ext w
  rw [kinkChoice, mem_ownerChoice_iff, fundedWages_eq, hN, isMaxOn_iff, mem_singleton_iff]
  constructor
  · rintro ⟨-, hmax⟩
    have h4 := hmax 4 (by norm_num)
    simp only [kinkNetIncome_eq, hm4] at h4
    rcases le_total w 4 with h | h
    · rw [max_eq_right (show w - 4 ≤ 0 by linarith)] at h4
      exact le_antisymm h (by linarith)
    · rw [max_eq_left (show (0 : ℝ) ≤ w - 4 by linarith)] at h4
      exact le_antisymm (by linarith) h
  · rintro rfl
    refine ⟨by norm_num, fun x _ ↦ ?_⟩
    simp only [kinkNetIncome_eq, hm4]
    rcases le_total x 4 with h | h
    · rw [max_eq_right (show x - 4 ≤ 0 by linarith)]
      linarith
    · rw [max_eq_left (show (0 : ℝ) ≤ x - 4 by linarith)]
      linarith

theorem kink_netIncome :
    kinkNetIncome 4 = 26 / 5 ∧ kinkNetIncome 0 = 4 ∧ kinkNetIncome 8 = 24 / 5 := by
  norm_num [kinkNetIncome_eq]

theorem kinkSchedule_hasDerivWithinAt_Iic :
    HasDerivWithinAt kinkSchedule.tax (1 / 5) (Iic 4) 4 := by
  have h : HasDerivWithinAt (fun x : ℝ ↦ 1 / 5 * x) (1 / 5) (Iic 4) 4 := by
    simpa using ((hasDerivAt_id' (4 : ℝ)).const_mul (1 / 5 : ℝ)).hasDerivWithinAt
  refine h.congr_of_mem (fun x hx ↦ ?_) (mem_Iic.2 le_rfl)
  rw [kinkSchedule_tax, max_eq_right (show x - 4 ≤ 0 by linarith [mem_Iic.1 hx])]
  ring

theorem kinkSchedule_hasDerivWithinAt_Ici :
    HasDerivWithinAt kinkSchedule.tax (3 / 5) (Ici 4) 4 := by
  have h : HasDerivWithinAt (fun x : ℝ ↦ 3 / 5 * x - 8 / 5) (3 / 5) (Ici 4) 4 := by
    simpa using
      (((hasDerivAt_id' (4 : ℝ)).const_mul (3 / 5 : ℝ)).sub_const (8 / 5 : ℝ)).hasDerivWithinAt
  refine h.congr_of_mem (fun x hx ↦ ?_) (mem_Ici.2 le_rfl)
  rw [kinkSchedule_tax, max_eq_left (show (0 : ℝ) ≤ x - 4 by linarith [mem_Ici.1 hx])]
  ring

theorem corporate_hasDerivWithinAt (s : Set ℝ) (y : ℝ) :
    HasDerivWithinAt (fun y : ℝ ↦ 1 / 2 * y) (1 / 2) s y := by
  simpa using ((hasDerivAt_id' y).const_mul (1 / 2 : ℝ)).hasDerivWithinAt

theorem four_mem_kinkChoice : (4 : ℝ) ∈ kinkChoice := by
  rw [kinkChoice_eq]
  exact mem_singleton 4

/-- The left condition at the kink: `(1 + 1/4) * (1 - 1/5) * (1 - 1/2) = 1/2 ≤ 1 - 1/5`. -/
theorem kink_left_condition : (1 + 1 / 4 : ℝ) * (1 - 1 / 5) * (1 - 1 / 2) ≤ 1 - 1 / 5 :=
  marginal_left_of_mem_ownerChoice (T := kinkSchedule.tax) (C := fun y ↦ 1 / 2 * y) (p := 10)
    (c := 1 / 4) (δ := 1 / 5) (by norm_num) four_mem_kinkChoice (by norm_num)
    kinkSchedule_hasDerivWithinAt_Iic (corporate_hasDerivWithinAt _ _)

/-- The right condition at the kink: `1 - 3/5 ≤ (1 + 1/4) * (1 - 1/5) * (1 - 1/2) = 1/2`. -/
theorem kink_right_condition : (1 - 3 / 5 : ℝ) ≤ (1 + 1 / 4) * (1 - 1 / 5) * (1 - 1 / 2) :=
  marginal_right_of_mem_ownerChoice (T := kinkSchedule.tax) (C := fun y ↦ 1 / 2 * y) (p := 10)
    (c := 1 / 4) (δ := 1 / 5) (by norm_num) four_mem_kinkChoice
    (by norm_num [remainingProfit]) kinkSchedule_hasDerivWithinAt_Ici
    (corporate_hasDerivWithinAt _ _)

/-- A personal schedule with rate `0` up to `2` and `1/2` above. -/
def plateauPersonal : Brackets 1 where
  threshold := ![2]
  rate := ![0, 1 / 2]
  threshold_pos j := by fin_cases j; norm_num
  threshold_strictMono i j hij := absurd hij (by rw [Subsingleton.elim i j]; exact lt_irrefl _)

/-- A corporate schedule with rate `0` up to `4` and `1/2` above. -/
def plateauCorporate : Brackets 1 where
  threshold := ![4]
  rate := ![0, 1 / 2]
  threshold_pos j := by fin_cases j; norm_num
  threshold_strictMono i j hij := absurd hij (by rw [Subsingleton.elim i j]; exact lt_irrefl _)

/-- The owner's choice under the two schedules, with profit `8` and `c = δ = 0`. -/
def plateauChoice : Set ℝ :=
  ownerChoice plateauPersonal.tax plateauCorporate.tax 8 0 0

/-- The owner's net income under the two schedules. -/
def plateauNetIncome (w : ℝ) : ℝ :=
  ownerNetIncome plateauPersonal.tax plateauCorporate.tax 8 0 0 w

theorem plateauNetIncome_eq (w : ℝ) :
    plateauNetIncome w = 8 - (max (w - 2) 0 + max (4 - w) 0) / 2 := by
  have hT (x : ℝ) : plateauPersonal.tax x = 1 / 2 * max (x - 2) 0 := by
    norm_num [Brackets.tax, plateauPersonal, Fin.sum_univ_one]
  have hC (y : ℝ) : plateauCorporate.tax y = 1 / 2 * max (y - 4) 0 := by
    norm_num [Brackets.tax, plateauCorporate, Fin.sum_univ_one]
  simp only [plateauNetIncome, ownerNetIncome, netIncome, hT, hC, remainingProfit]
  rw [show 8 - (1 + 0) * w - 4 = 4 - w by ring]
  ring

theorem plateau_netIncome :
    plateauNetIncome 0 = 6 ∧ plateauNetIncome 2 = 7 ∧ plateauNetIncome 4 = 7 ∧
      plateauNetIncome 8 = 5 := by
  norm_num [plateauNetIncome_eq]

/-- Every wage between the two kinks is chosen. -/
theorem plateauChoice_eq : plateauChoice = Icc 2 4 := by
  have hN : ownerNetIncome plateauPersonal.tax plateauCorporate.tax 8 0 0 = plateauNetIncome := rfl
  ext w
  rw [plateauChoice, mem_ownerChoice_iff, hN, isMaxOn_iff, mem_Icc]
  constructor
  · rintro ⟨-, hmax⟩
    have h2 := hmax 2 (by norm_num [mem_fundedWages, remainingProfit])
    rw [plateau_netIncome.2.1, plateauNetIncome_eq] at h2
    constructor <;>
      linarith [le_max_left (w - 2) 0, le_max_right (w - 2) 0, le_max_left (4 - w) 0,
        le_max_right (4 - w) 0]
  · rintro ⟨h2, h4⟩
    refine ⟨mem_fundedWages.2 ⟨by linarith, by simp only [remainingProfit]; linarith⟩,
      fun x _ ↦ ?_⟩
    rw [plateauNetIncome_eq, plateauNetIncome_eq, max_eq_left (show (0 : ℝ) ≤ w - 2 by linarith),
      max_eq_left (show (0 : ℝ) ≤ 4 - w by linarith)]
    linarith [le_max_left (x - 2) 0, le_max_left (4 - x) 0]

end MathEconLibExamples.Taxation.WagesDividends
