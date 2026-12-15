/-
Copyright (c) 2026 Bradford Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bradford Cowgill
-/
module

public import MathEconLib.Probability.FinDist.Measure
public import MathEconLib.ScoringRule.Basic

/-!
# Scoring rules on finite outcome spaces

On a finite discrete outcome space, every real-valued reward is integrable under every admissible
belief. Expected scores are finite sums weighted by the belief, so truthful optimality and strict
truthful optimality can be checked by comparing these sums.
-/

@[expose] public noncomputable section

open BigOperators MeasureTheory MathEconLib.Probability

namespace MathEconLib.ScoringRule

variable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
variable {D : Set (ProbabilityMeasure Ω)} (S : ScoringRule D)

private theorem toMeasure_equivStdSimplex (P : ProbabilityMeasure Ω) :
    FinDist.toMeasure (ProbabilityMeasure.equivStdSimplex P) = (P : Measure Ω) := by
  simpa only [Equiv.symm_apply_apply] using
    FinDist.toMeasure_eq_equivStdSimplex_symm (ProbabilityMeasure.equivStdSimplex P)

/-- The expected score is the sum of the reported rewards weighted by the true law. -/
theorem expectedScore_eq_sum (P Q : D) :
    S.expectedScore P Q = ∑ y, (ProbabilityMeasure.equivStdSimplex P.val) y * S Q y := by
  simpa only [expectedScore, FinDist.expect_eq_sum, FinDist.pmf_eq_coe, smul_eq_mul,
    toMeasure_equivStdSimplex] using
    (FinDist.expect_eq_integral (ProbabilityMeasure.equivStdSimplex P.val) (S Q)).symm

omit [Fintype Ω] in
/-- Every score comparison on a finite discrete outcome space is integrable. -/
theorem hasIntegrableScores_of_finite [Finite Ω] : S.HasIntegrableScores := by
  let _ := Fintype.ofFinite Ω
  intro P Q
  rw [← toMeasure_equivStdSimplex P.val]
  exact FinDist.integrable_toMeasure _ (S Q)

/-- Propriety on a finite discrete space is equivalent to weak truthful optimality in the weighted
sums of rewards. -/
theorem isProper_iff_sum :
    S.IsProper ↔ ∀ P Q : D,
      (∑ y, (ProbabilityMeasure.equivStdSimplex P.val) y * S Q y) ≤
        ∑ y, (ProbabilityMeasure.equivStdSimplex P.val) y * S P y := by
  rw [S.isProper_iff, and_iff_right S.hasIntegrableScores_of_finite]
  simp_rw [truthfulScore, expectedScore_eq_sum]

/-- Strict propriety on a finite discrete space is equivalent to strict truthful optimality in
the weighted sums of rewards for every distinct report. -/
theorem isStrictlyProper_iff_sum :
    S.IsStrictlyProper ↔ ∀ P Q : D, Q ≠ P →
      (∑ y, (ProbabilityMeasure.equivStdSimplex P.val) y * S Q y) <
        ∑ y, (ProbabilityMeasure.equivStdSimplex P.val) y * S P y := by
  rw [S.isStrictlyProper_iff, and_iff_right S.hasIntegrableScores_of_finite]
  simp_rw [truthfulScore, expectedScore_eq_sum]

end MathEconLib.ScoringRule
