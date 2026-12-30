/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

import MathEconLib.Production.CounterfactualProfit
import MathEconLib.Production.RichPrices

/-! Technology recovery uses the firm interface independently of any welfare or taxation problem. -/

set_option linter.privateModule false

assert_not_exists MathEconLib.Competition.Pigou.Problem
assert_not_exists MathEconLib.Welfare.isMaxOn_welfare_of_schedule_support

#check MathEconLib.Firm.AttainsProfit
#check MathEconLib.Production.eq_observedHull_validPriceBounds_iff
#check MathEconLib.Production.observedHull_validPriceBounds_eq_closure_convexHull
#check MathEconLib.Production.RichPrices.eq_observedHull_of_recession
