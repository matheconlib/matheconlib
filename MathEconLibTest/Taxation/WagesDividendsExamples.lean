/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import MathEconLibExamples

/-! Regression checks of the flat-rate wages-or-dividends example, imported through the examples
umbrella. -/

public section

namespace MathEconLibTest.Taxation.WagesDividendsExamples

open Set MathEconLibExamples.Taxation.WagesDividends

theorem fundedWages_eq_pin : MathEconLib.Taxation.fundedWages 10 (1 / 4) = Icc 0 8 :=
  fundedWages_eq

theorem wagesChoice_pin : flatChoice (2 / 5) = {8} :=
  wagesChoice

theorem dividendsChoice_pin : flatChoice (3 / 5) = {0} :=
  dividendsChoice

theorem tieChoice_pin : flatChoice (1 / 2) = Icc 0 8 :=
  tieChoice

theorem wages_netIncome_pin : flatNetIncome (2 / 5) 8 = 24 / 5 ∧ flatNetIncome (2 / 5) 0 = 4 :=
  wages_netIncome

theorem dividends_netIncome_pin :
    flatNetIncome (3 / 5) 0 = 4 ∧ flatNetIncome (3 / 5) 8 = 16 / 5 :=
  dividends_netIncome

theorem tie_netIncome_pin : flatNetIncome (1 / 2) 0 = 4 ∧ flatNetIncome (1 / 2) 8 = 4 :=
  tie_netIncome

theorem kinkSchedule_tax_pin (x : ℝ) :
    kinkSchedule.tax x = 1 / 5 * x + 2 / 5 * max (x - 4) 0 :=
  kinkSchedule_tax x

theorem kinkChoice_eq_pin : kinkChoice = {4} :=
  kinkChoice_eq

theorem kink_netIncome_pin :
    kinkNetIncome 4 = 26 / 5 ∧ kinkNetIncome 0 = 4 ∧ kinkNetIncome 8 = 24 / 5 :=
  kink_netIncome

theorem kinkSchedule_hasDerivWithinAt_Iic_pin :
    HasDerivWithinAt kinkSchedule.tax (1 / 5) (Iic 4) 4 :=
  kinkSchedule_hasDerivWithinAt_Iic

theorem kinkSchedule_hasDerivWithinAt_Ici_pin :
    HasDerivWithinAt kinkSchedule.tax (3 / 5) (Ici 4) 4 :=
  kinkSchedule_hasDerivWithinAt_Ici

theorem kink_left_condition_pin : (1 + 1 / 4 : ℝ) * (1 - 1 / 5) * (1 - 1 / 2) ≤ 1 - 1 / 5 :=
  kink_left_condition

theorem kink_right_condition_pin : (1 - 3 / 5 : ℝ) ≤ (1 + 1 / 4) * (1 - 1 / 5) * (1 - 1 / 2) :=
  kink_right_condition

theorem plateau_netIncome_pin :
    plateauNetIncome 0 = 6 ∧ plateauNetIncome 2 = 7 ∧ plateauNetIncome 4 = 7 ∧
      plateauNetIncome 8 = 5 :=
  plateau_netIncome

theorem plateauChoice_eq_pin : plateauChoice = Icc 2 4 :=
  plateauChoice_eq

/-- The choice contains wages between the two kinks. -/
theorem three_mem_plateauChoice : (3 : ℝ) ∈ plateauChoice := by
  rw [plateauChoice_eq]
  norm_num

#print axioms tieChoice

#print axioms kinkChoice_eq

#print axioms plateauChoice_eq

end MathEconLibTest.Taxation.WagesDividendsExamples

end
