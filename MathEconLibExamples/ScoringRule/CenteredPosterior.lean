/-
Copyright (c) 2026 Bradford Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bradford Cowgill
-/
module

import MathEconLib.Probability.FinDist.ConvexIndependence
import MathEconLib.ScoringRule.Brier
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Finite posterior scores with a common truthful expected reward

Centered separation constructs a score with truthful expected reward zero on a convexly
independent family of posterior laws. For binary laws with agreement probability `3 / 4`, an
explicit score pays `1 / 4` minus the indicator of a mismatch. The two expected rewards are zero
for truth and `-1 / 2` for a misreport.

On the Bernoulli family with success probabilities `0`, `1 / 2`, and `1`, the middle law is a
mixture of the endpoints. A score with common truthful expected reward zero is impossible under
strict propriety, whereas the Brier score is strictly proper with truthful expected rewards
`1`, `1 / 2`, and `1`.
-/

set_option linter.privateModule false

noncomputable section

open MathEconLib.Probability MeasureTheory

namespace MathEconLib.Examples.ScoringRule.CenteredPosterior

private theorem expect_neg {J : Type*} [Fintype J] (p : FinDist J) (row : J → ℝ) :
    p.expect (-row) = -(p.expect row) := by
  simpa using p.expect_smul (-1 : ℝ) row

private theorem exists_centered_scores_iff {T J : Type*} [Finite T] [Fintype J]
    (p : T → FinDist J) :
    (∃ S : T → J → ℝ, (∀ t, (p t).expect (S t) = 0) ∧
        ∀ t r, r ≠ t → (p t).expect (S r) < 0) ↔
      ConvexIndependent ℝ (fun t ↦ (p t).pmf) := by
  classical
  let _ := Fintype.ofFinite T
  rw [← FiniteMixture.forall_not_isMixture_iff_convexIndependent]
  constructor
  · rintro ⟨S, hself, hstrict⟩ r
    apply (FiniteMixture.not_isMixture_iff_exists_centered (fun t : {t // t ≠ r} ↦ p t) (p r)).mpr
    refine ⟨-S r, by simp [expect_neg, hself], fun t ↦ ?_⟩
    simpa [expect_neg] using hstrict t r (Ne.symm t.property)
  · intro hind
    have hcharge (r : T) := (FiniteMixture.not_isMixture_iff_exists_centered
      (fun t : {t // t ≠ r} ↦ p t) (p r)).mp (hind r)
    choose ℓ hself hstrict using hcharge
    refine ⟨fun r ↦ -ℓ r, fun t ↦ by simp [expect_neg, hself], ?_⟩
    intro t r hrt
    simpa [expect_neg] using hstrict r ⟨t, Ne.symm hrt⟩

private def bernoulli (q : unitInterval) : FinDist Bool :=
  ⟨fun y ↦ if y then (q : ℝ) else 1 - (q : ℝ), fun y ↦ by
    cases y
    · exact sub_nonneg.mpr q.property.2
    · exact q.property.1, by
    rw [Fintype.sum_bool]
    simp⟩

private theorem bernoulli_apply (q : unitInterval) (y : Bool) :
    bernoulli q y = if y then (q : ℝ) else 1 - (q : ℝ) := rfl

private abbrev law (p : FinDist Bool) : ProbabilityMeasure Bool :=
  ProbabilityMeasure.equivStdSimplex.symm p

private abbrev domain {T : Type*} (p : T → FinDist Bool) : Set (ProbabilityMeasure Bool) :=
  Set.range (fun t ↦ law (p t))

private def report {T : Type*} (p : T → FinDist Bool) (t : T) : domain p :=
  ⟨law (p t), Set.mem_range_self t⟩

private theorem expectedScore_report {T : Type*} {p : T → FinDist Bool}
    (S : ScoringRule (domain p)) (t : T) (Q : domain p) :
    S.expectedScore (report p t) Q = (p t).expect (S Q) := by
  rw [ScoringRule.expectedScore_eq_sum, FinDist.expect_eq_sum]
  simp [report, FinDist.pmf_eq_coe, smul_eq_mul]

private def matching (t : Bool) : FinDist Bool :=
  bernoulli ⟨if t then 3 / 4 else 1 / 4, by cases t <;> norm_num [Set.mem_Icc]⟩

example (t : Bool) : matching t t = 3 / 4 := by
  cases t <;> norm_num [matching, bernoulli_apply]

private def matchingScore (r y : Bool) : ℝ :=
  1 / 4 - if y = r then 0 else 1

private theorem matching_expectedScore (t r : Bool) :
    (matching t).expect (matchingScore r) = if t = r then 0 else -1 / 2 := by
  rw [FinDist.expect_eq_sum, Fintype.sum_bool]
  cases t <;> cases r <;> norm_num [matching, matchingScore, FinDist.pmf_eq_coe, bernoulli_apply]

private theorem matching_convexIndependent :
    ConvexIndependent ℝ (fun t ↦ (matching t).pmf) := by
  refine (exists_centered_scores_iff matching).mp ⟨matchingScore, ?_, ?_⟩
  · intro t
    simp [matching_expectedScore]
  · intro t r hrt
    norm_num [matching_expectedScore, Ne.symm hrt]

/-- Centered separation gives a strictly proper score on the two admissible posterior laws. -/
example : ∃ S : ScoringRule (domain matching),
    S.IsStrictlyProper ∧ ∀ P, S.truthfulScore P = 0 := by
  obtain ⟨rows, hself, hstrict⟩ := (exists_centered_scores_iff matching).mpr
    matching_convexIndependent
  have hinj : Function.Injective (fun t ↦ law (matching t)) := fun t r h ↦
    matching_convexIndependent.injective (congrArg FinDist.pmf
      (ProbabilityMeasure.equivStdSimplex.symm.injective h))
  let e : Bool ≃ domain matching := Equiv.ofInjective _ hinj
  let S : ScoringRule (domain matching) := fun Q ↦ rows (e.symm Q)
  have hscore (t r : Bool) : S.expectedScore (e t) (e r) = (matching t).expect (rows r) := by
    change S.expectedScore (report matching t) (e r) = _
    rw [expectedScore_report]
    simp [S]
  have hzero (P : domain matching) : S.truthfulScore P = 0 := by
    obtain ⟨t, rfl⟩ := e.surjective P
    rw [ScoringRule.truthfulScore, hscore, hself]
  refine ⟨S, S.isStrictlyProper_iff.mpr ⟨S.hasIntegrableScores_of_finite, ?_⟩, hzero⟩
  intro P Q hQP
  obtain ⟨t, rfl⟩ := e.surjective P
  obtain ⟨r, rfl⟩ := e.surjective Q
  rw [hscore, hzero]
  exact hstrict t r (fun h ↦ hQP (congrArg e h))

private def boundary (t : Fin 3) : FinDist Bool :=
  bernoulli ⟨(t.val : ℝ) / 2, by fin_cases t <;> norm_num [Set.mem_Icc]⟩

private theorem middle_law :
    boundary 1 = FinDist.mixture ⟨1 / 2, by norm_num [Set.mem_Icc]⟩ (boundary 0) (boundary 2) := by
  apply FinDist.ext
  intro y
  rw [FinDist.mixture_pmf]
  cases y <;> norm_num [FinDist.pmf_eq_coe, boundary, bernoulli_apply]

/-- The middle law averages the endpoint laws, precluding a score with common truthful zero. -/
example : ¬ ∃ S : Fin 3 → Bool → ℝ, (∀ t, (boundary t).expect (S t) = 0) ∧
    ∀ t r, r ≠ t → (boundary t).expect (S r) < 0 := by
  rintro ⟨S, hself, hstrict⟩
  have h0 := hstrict 0 1 (by decide)
  have h2 := hstrict 2 1 (by decide)
  have h1 := hself 1
  rw [middle_law, FinDist.expect_mixture] at h1
  norm_num [smul_eq_mul] at h1
  linarith

private def boundaryBrier : ScoringRule (domain boundary) :=
  ScoringRule.brier.restrict (Set.subset_univ _)

example : boundaryBrier.IsStrictlyProper :=
  ScoringRule.brier_isStrictlyProper.restrict _

example (t : Fin 3) :
    boundaryBrier.truthfulScore (report boundary t) = if t = 1 then 1 / 2 else 1 := by
  rw [ScoringRule.truthfulScore, expectedScore_report, FinDist.expect_eq_sum, Fintype.sum_bool]
  fin_cases t <;>
    norm_num [boundaryBrier, ScoringRule.restrict, ScoringRule.brier_apply, Fintype.sum_bool,
      FinDist.pmf_eq_coe, report, boundary, bernoulli_apply]

end MathEconLib.Examples.ScoringRule.CenteredPosterior
