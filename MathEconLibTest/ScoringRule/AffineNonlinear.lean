/-
Copyright (c) 2026 Bradford Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bradford Cowgill
-/
module

import MathEconLib.Probability.FinDist.Measure
import MathEconLib.ScoringRule
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cubing a strictly proper binary score can destroy propriety

Sven Hardy Benson's example uses the Bernoulli laws with success probabilities `3 / 4` and
`7 / 8`. Cubing the quadratic reward makes the latter report preferable under the former law.
-/

set_option linter.privateModule false

noncomputable section

open MeasureTheory MathEconLib MathEconLib.Probability

namespace MathEconLibTest.ScoringRuleAffineNonlinear

private def bernoulli (p : unitInterval) : ProbabilityMeasure (Fin 2) :=
  ProbabilityMeasure.equivStdSimplex.symm (FinDist.mixture p (FinDist.pure 1) (FinDist.pure 0))

private def threeQuarters : unitInterval := ⟨3 / 4, by constructor <;> norm_num⟩
private def sevenEighths : unitInterval := ⟨7 / 8, by constructor <;> norm_num⟩

private def domain : Set (ProbabilityMeasure (Fin 2)) :=
  {bernoulli threeQuarters, bernoulli sevenEighths}

private def reportThreeQuarters : domain := ⟨bernoulli threeQuarters, by simp [domain]⟩
private def reportSevenEighths : domain := ⟨bernoulli sevenEighths, by simp [domain]⟩

private def reportDist (P : domain) : FinDist (Fin 2) :=
  ProbabilityMeasure.equivStdSimplex P.val

private def successProbability (P : domain) : ℝ := (reportDist P).pmf 1

private theorem successProbability_bernoulli (p : unitInterval) (hp : bernoulli p ∈ domain) :
    successProbability ⟨bernoulli p, hp⟩ = (p : ℝ) := by
  simp only [successProbability, reportDist, bernoulli, Equiv.apply_symm_apply,
    FinDist.mixture_pmf, FinDist.pure_pmf]
  simp

private theorem mass_at_zero (P : domain) : (reportDist P).pmf 0 = 1 - successProbability P :=
  eq_sub_of_add_eq (reportDist P).sum_pmf_two

private theorem successProbability_injective : Function.Injective successProbability := by
  intro P Q h
  apply Subtype.ext
  apply ProbabilityMeasure.equivStdSimplex.injective
  change reportDist P = reportDist Q
  apply FinDist.ext
  exact Fin.forall_fin_two.mpr ⟨by rw [mass_at_zero, mass_at_zero, h], h⟩

private theorem toMeasure_reportDist (P : domain) :
    (reportDist P).toMeasure = (P.val : Measure (Fin 2)) := by
  simpa only [reportDist, Equiv.symm_apply_apply] using
    (reportDist P).toMeasure_eq_equivStdSimplex_symm

private theorem integrable_scores (S : ScoringRule domain) : S.HasIntegrableScores := by
  intro P Q
  rw [← toMeasure_reportDist]
  exact (reportDist P).integrable_toMeasure (S Q)

private theorem expectedScore_eq (S : ScoringRule domain) (P Q : domain) :
    S.expectedScore P Q = (1 - successProbability P) * S Q 0 + successProbability P * S Q 1 := by
  rw [ScoringRule.expectedScore, ← toMeasure_reportDist, ← FinDist.expect_eq_integral,
    FinDist.expect_eq_sum, Fin.sum_univ_two, mass_at_zero, smul_eq_mul, smul_eq_mul]
  rfl

private def binaryScore : ScoringRule domain :=
  fun Q y ↦ 1 - 2 * (successProbability Q - (y.val : ℝ)) ^ 2

private theorem binaryScore_regret (P Q : domain) :
    binaryScore.regret P Q = 2 * (successProbability P - successProbability Q) ^ 2 := by
  rw [ScoringRule.regret, ScoringRule.truthfulScore, expectedScore_eq, expectedScore_eq]
  norm_num [binaryScore]
  ring

private theorem binaryScore_strictlyProper : binaryScore.IsStrictlyProper := by
  refine binaryScore.isStrictlyProper_iff.mpr ⟨integrable_scores binaryScore, ?_⟩
  intro P Q hQP
  apply sub_pos.mp
  change 0 < binaryScore.regret P Q
  rw [binaryScore_regret]
  have hprob : successProbability P ≠ successProbability Q :=
    fun h ↦ hQP.symm (successProbability_injective h)
  exact mul_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.mpr hprob))

private def cubedScore : ScoringRule domain := fun Q y ↦ binaryScore Q y ^ 3

private theorem cubed_truthfulScore : cubedScore.truthfulScore reportThreeQuarters = 257 / 512 := by
  rw [ScoringRule.truthfulScore, expectedScore_eq]
  norm_num [cubedScore, binaryScore, reportThreeQuarters,
    successProbability_bernoulli, threeQuarters]

private theorem cubed_deviatingScore :
    cubedScore.expectedScore reportThreeQuarters reportSevenEighths = 21115 / 32768 := by
  rw [expectedScore_eq]
  norm_num [cubedScore, binaryScore, reportThreeQuarters, reportSevenEighths,
    successProbability_bernoulli, threeQuarters, sevenEighths]

example : binaryScore.IsStrictlyProper ∧ StrictMono (fun x : ℝ ↦ x ^ 3) ∧
    cubedScore.HasIntegrableScores ∧ ¬ cubedScore.IsProper := by
  refine ⟨binaryScore_strictlyProper, Odd.strictMono_pow (by decide),
    integrable_scores cubedScore, ?_⟩
  intro h
  have hle := h.expectedScore_le reportThreeQuarters reportSevenEighths
  rw [cubed_deviatingScore, cubed_truthfulScore] at hle
  norm_num at hle

end MathEconLibTest.ScoringRuleAffineNonlinear
