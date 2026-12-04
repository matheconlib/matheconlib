/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib.ValueDistribution

/-! # Stochastic dominance through the value-distribution umbrella -/

open MathEconLib MeasureTheory

example {D₁ D₂ : ValueDistribution}
    (h : StochasticLE (D₁ : Measure ℝ) (D₂ : Measure ℝ)) (price : ℝ) :
    D₁.probAtLeast price ≤ D₂.probAtLeast price :=
  ValueDistribution.probAtLeast_le_of_stochasticLE h price
