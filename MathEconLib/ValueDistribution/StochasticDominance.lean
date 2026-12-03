/-
Copyright (c) 2026 Jingyuan Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingyuan Li
-/
module

public import MathEconLib.ForMathlib.MeasureTheory.StochasticDominance
public import MathEconLib.ValueDistribution.Demand

/-!
# Demand under first-order stochastic dominance

If one value distribution is stochastically below another, demand at every posted price is weakly
higher under the larger distribution. Demand `probAtLeast` is the probability of the closed upper
tail `[price, ∞)`, which is a measurable upper set, so the comparison follows directly from the
definition of `StochasticLE`. Buyers who are indifferent at the posted price are counted.

## Main statements

* `MathEconLib.ValueDistribution.probAtLeast_le_of_stochasticLE`: a stochastically larger value
  distribution has weakly higher demand at every price.
-/

@[expose] public section

open MeasureTheory Set

namespace MathEconLib

namespace ValueDistribution

/-- **Demand under first-order stochastic dominance.** If the value distribution `D₁` is
stochastically below `D₂`, then demand under `D₂` is weakly higher at every posted price. -/
theorem probAtLeast_le_of_stochasticLE {D₁ D₂ : ValueDistribution}
    (h : StochasticLE (D₁ : Measure ℝ) (D₂ : Measure ℝ)) (price : ℝ) :
    D₁.probAtLeast price ≤ D₂.probAtLeast price := by
  rw [probAtLeast, probAtLeast, ← D₁.measureReal_eq_coe_coeFn, ← D₂.measureReal_eq_coe_coeFn,
    measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (h measurableSet_Ici (isUpperSet_Ici price))

end ValueDistribution

end MathEconLib
