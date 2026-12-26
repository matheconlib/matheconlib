/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib.Probability.FinDist.Measure
import MathEconLib.ScoringRule

/-! # Finite expected scores via the public probability bridge -/

open MeasureTheory MathEconLib MathEconLib.Probability
open scoped BigOperators

namespace MathEconLibTest.ScoringRuleFinite

example {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    {D : Set (ProbabilityMeasure Ω)} (S : ScoringRule D) (P Q : D) :
    S.expectedScore P Q =
      ∑ y, FinDist.pmf (ProbabilityMeasure.equivStdSimplex P.val) y • S Q y := by
  let d : FinDist Ω := ProbabilityMeasure.equivStdSimplex P.val
  change S.expectedScore P Q = ∑ y, d.pmf y • S Q y
  have h : d.toMeasure = (P.val : Measure Ω) := by
    simpa only [d, Equiv.symm_apply_apply] using
      (FinDist.toMeasure_eq_equivStdSimplex_symm d)
  rw [← FinDist.expect_eq_sum, FinDist.expect_eq_integral, h]
  rfl

end MathEconLibTest.ScoringRuleFinite
