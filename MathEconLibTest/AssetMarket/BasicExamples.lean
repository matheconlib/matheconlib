/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

import MathEconLibExamples.AssetMarket.TwoState

/-!
# Two-state market regressions

Check the cost of the explicit hedge and the failure of replication when only the
bond trades.
-/

namespace MathEconLibTest.AssetMarket

open MathEconLib.Examples.TwoState

example : market.IsComplete := complete

example (x y : ℝ) : market.cost (hedge x y) = x / 4 + y / 2 := cost_hedge x y

example : ![(1 : ℝ), 0] ∉ bondOnly.marketed := unit_claim_notMem

example : ¬bondOnly.IsComplete := incomplete

end MathEconLibTest.AssetMarket
