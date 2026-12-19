/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import MathEconLib.Taxation.WagesDividends

import Mathlib.Tactic.NormNum

/-!
# Wages or dividends with flat rates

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

end MathEconLibExamples.Taxation.WagesDividends
