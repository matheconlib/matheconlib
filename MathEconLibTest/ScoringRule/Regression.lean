/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib.ScoringRule
import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-! # Scoring-rule client regressions

On the same two-report domain, an event score is strictly proper but a reciprocal score with
all totalized expectations zero is not proper.
-/

set_option linter.privateModule false

noncomputable section

open MeasureTheory Set MathEconLib

namespace MathEconLibTest.ScoringRuleRegression

private def point : ProbabilityMeasure ℝ :=
  ⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure⟩

private def uniform : ProbabilityMeasure ℝ :=
  ⟨volume.restrict (Ioc 0 1), ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    norm_num⟩⟩

private def domain : Set (ProbabilityMeasure ℝ) := {point, uniform}

private def pointReport : domain := ⟨point, by simp [domain]⟩
private def uniformReport : domain := ⟨uniform, by simp [domain]⟩

private theorem cases_report (P : domain) : P = pointReport ∨ P = uniformReport := by
  rcases (show P.val = point ∨ P.val = uniform by simpa [domain] using P.property) with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)

private theorem uniform_zero : (uniform : Measure ℝ) {0} = 0 := by
  change volume.restrict (Ioc (0 : ℝ) 1) {0} = 0
  rw [Measure.restrict_apply (measurableSet_singleton 0)]
  simp

private theorem reports_ne : uniformReport ≠ pointReport := by
  intro h
  have hm := congrArg (fun P : domain ↦ (P.val : Measure ℝ) {0}) h
  change (uniform : Measure ℝ) {0} = Measure.dirac (0 : ℝ) {0} at hm
  rw [uniform_zero, Measure.dirac_apply_of_mem (mem_singleton 0)] at hm
  exact zero_ne_one hm

private def eventScore : ScoringRule domain := fun Q ↦ by
  classical
  exact if Q = pointReport then ({0} : Set ℝ).indicator 1
    else (({0} : Set ℝ)ᶜ).indicator 1

private theorem uniform_compl : (uniform : Measure ℝ) ({0} : Set ℝ)ᶜ = 1 := by
  rw [measure_compl (measurableSet_singleton 0) (by simp [uniform_zero]), uniform_zero]
  simp

private theorem event_integrable : eventScore.HasIntegrableScores := by
  intro P Q
  classical
  unfold eventScore
  split
  · exact (integrable_const (1 : ℝ)).indicator (measurableSet_singleton 0)
  · exact (integrable_const (1 : ℝ)).indicator (measurableSet_singleton 0).compl

open scoped Classical in
private theorem event_scores (P Q : domain) :
    eventScore.expectedScore P Q = if Q = P then 1 else 0 := by
  classical
  rcases cases_report P with rfl | rfl <;> rcases cases_report Q with rfl | rfl
  · change (∫ y, eventScore pointReport y ∂Measure.dirac (0 : ℝ)) = _
    rw [integral_dirac]
    simp [eventScore]
  · change (∫ y, eventScore uniformReport y ∂Measure.dirac (0 : ℝ)) = _
    rw [integral_dirac]
    simp [eventScore, reports_ne]
  · change (∫ y, eventScore pointReport y ∂(uniform : Measure ℝ)) = _
    have h : eventScore pointReport = ({0} : Set ℝ).indicator 1 := by
      funext y
      simp [eventScore]
    rw [h, integral_indicator_one (measurableSet_singleton (0 : ℝ)), measureReal_def, uniform_zero]
    simp [Ne.symm reports_ne]
  · change (∫ y, eventScore uniformReport y ∂(uniform : Measure ℝ)) = _
    have h : eventScore uniformReport = (({0} : Set ℝ)ᶜ).indicator 1 := by
      funext y
      simp [eventScore, reports_ne]
    rw [h, integral_indicator_one (measurableSet_singleton (0 : ℝ)).compl,
      measureReal_def, uniform_compl]
    simp

private theorem event_strictlyProper : eventScore.IsStrictlyProper := by
  refine eventScore.isStrictlyProper_iff.mpr ⟨event_integrable, ?_⟩
  intro P Q h
  classical
  rw [ScoringRule.truthfulScore, event_scores, event_scores]
  simp [h]

private theorem event_regret : eventScore.regret pointReport uniformReport = 1 := by
  classical
  simp [ScoringRule.regret, ScoringRule.truthfulScore, event_scores, reports_ne]


/-- A nonconstant report-independent offset on the existing two-law domain. -/
private def eventOffset : ℝ → ℝ := ({0} : Set ℝ).indicator 1

private theorem eventOffset_integrable (P : domain) :
    Integrable eventOffset (P.val : Measure ℝ) :=
  (integrable_const (1 : ℝ)).indicator (measurableSet_singleton 0)

example : (eventScore.affine 2 eventOffset).IsStrictlyProper :=
  event_strictlyProper.affine 2 eventOffset (by norm_num) eventOffset_integrable

example : (eventScore.affine 2 eventOffset).regret pointReport uniformReport = 2 := by
  rw [eventScore.regret_affine 2 eventOffset event_integrable eventOffset_integrable,
    event_regret, mul_one]

example : ¬ (eventScore.affine 0 eventOffset).IsStrictlyProper := by
  intro h
  have hz : (eventScore.affine 0 eventOffset).regret pointReport uniformReport = 0 := by
    rw [eventScore.regret_affine 0 eventOffset event_integrable eventOffset_integrable, zero_mul]
  exact reports_ne ((h.regret_eq_zero_iff pointReport uniformReport).mp hz)

private def reciprocalScore : ScoringRule domain := fun Q y ↦ by
  classical
  exact if Q = pointReport then y⁻¹ else 0

private theorem reciprocal_nonintegrable :
    ¬ Integrable (reciprocalScore pointReport) (uniformReport.val : Measure ℝ) := by
  classical
  intro h
  have hOn : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Ioc 0 1) volume := by
    change Integrable (reciprocalScore pointReport) (volume.restrict (Ioc 0 1)) at h
    have hpoint : reciprocalScore pointReport = fun x : ℝ ↦ x⁻¹ := by
      funext x
      simp [reciprocalScore]
    rwa [hpoint] at h
  have hI : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume 0 1 := by
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).2 hOn
  rcases intervalIntegrable_inv_iff.mp hI with he | hn
  · exact zero_ne_one he
  · apply hn
    rw [uIcc_of_le zero_le_one]
    exact ⟨le_rfl, zero_le_one⟩

private theorem reciprocal_truthful_integrable (P : domain) :
    Integrable (reciprocalScore P) (P.val : Measure ℝ) := by
  classical
  rcases cases_report P with rfl | rfl
  · exact integrable_dirac (by simp)
  · have h : reciprocalScore uniformReport = fun _ : ℝ ↦ (0 : ℝ) := by
      funext x
      simp [reciprocalScore, reports_ne]
    rw [h]
    exact integrable_const 0

private theorem reciprocal_scores_zero (P Q : domain) :
    reciprocalScore.expectedScore P Q = 0 := by
  classical
  rcases cases_report Q with rfl | rfl
  · rcases cases_report P with rfl | rfl
    · simp [ScoringRule.expectedScore, reciprocalScore, pointReport, point, integral_dirac]
    · exact integral_undef reciprocal_nonintegrable
  · simp [ScoringRule.expectedScore, reciprocalScore, reports_ne]

example :
    (∀ P : domain, Integrable (reciprocalScore P) (P.val : Measure ℝ)) ∧
      (∀ P Q : domain, reciprocalScore.expectedScore P Q ≤ reciprocalScore.truthfulScore P) ∧
      ¬ reciprocalScore.IsProper := by
  refine ⟨reciprocal_truthful_integrable, ?_,
    fun h ↦ reciprocal_nonintegrable (h.integrable uniformReport pointReport)⟩
  intro P Q
  simp [ScoringRule.truthfulScore, reciprocal_scores_zero]

end MathEconLibTest.ScoringRuleRegression
