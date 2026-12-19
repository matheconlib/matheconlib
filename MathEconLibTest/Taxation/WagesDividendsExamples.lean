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

#print axioms tieChoice

end MathEconLibTest.Taxation.WagesDividendsExamples

end
