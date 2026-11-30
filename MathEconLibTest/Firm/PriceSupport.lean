/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

import MathEconLib.Firm.PriceSupport

/-! The firm interface and common-price theorem can be used independently. -/

set_option linter.privateModule false

assert_not_exists MathEconLib.Competition.Pigou.Problem
assert_not_exists MathEconLib.Welfare.isMaxOn_welfare_of_schedule_support

#check MathEconLib.Firm.exists_commonPrice_iff_numeraire_notMem_closedCone
