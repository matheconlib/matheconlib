/-
Copyright (c) 2026 Feng Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Feng Lin
-/
module

public import MathEconLib.Spatial.Gravity.FiniteSums
public import MathEconLib.Spatial.Gravity.TradeEquations

/-!
# Trade equations for gravity models

This layer states the price index, demand, and income equations for a trade kernel between origins
and destinations that carry measures. Start from `TradeEquations`.
`tradeEquations_iff_priceEquations` eliminates sales and leaves equations in prices. With finitely
many locations and counting measure, `tradeEquations_iff_sums` writes the equations as ordinary
sums.
-/
