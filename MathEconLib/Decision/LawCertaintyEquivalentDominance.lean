/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Decision.LawCertaintyEquivalent
public import MathEconLib.ForMathlib.MeasureTheory.StochasticDominance

/-!
# Certainty equivalents under first-order stochastic dominance

For a nondecreasing utility that is strictly increasing on the common wealth domain, a
stochastically larger law has a weakly larger certainty equivalent whenever both certainty
equivalents exist.
-/

@[expose] public section

open MeasureTheory

namespace MathEconLib.Decision

/-- First-order stochastic dominance orders existing certainty equivalents for a common utility.
The utility is nondecreasing on `ℝ` and strictly increasing on the domain of the certainty
equivalents. Each certainty-equivalent predicate supplies integrability under its law. -/
theorem IsLawCertaintyEquivalent.le_of_stochasticLE {u : ℝ → ℝ} {I : Set ℝ}
    {μ ν : ProbabilityMeasure ℝ} {c d : ℝ} (hc : IsLawCertaintyEquivalent u I μ c)
    (h : StochasticLE (μ : Measure ℝ) (ν : Measure ℝ)) (hu : Monotone u)
    (hstrict : StrictMonoOn u I) (hd : IsLawCertaintyEquivalent u I ν d) : c ≤ d := by
  apply (hstrict.le_iff_le hc.1 hd.1).mp
  rw [hc.2.2, hd.2.2]
  exact h.integral_le hu.measurable hu hc.2.1 hd.2.1

end MathEconLib.Decision
