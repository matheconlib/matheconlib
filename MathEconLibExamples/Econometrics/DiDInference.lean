/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.StaggeredDiD
public import MathEconLibExamples.Econometrics.DiDConfidence
public import MathEconLibExamples.Econometrics.DiDSampling
import Mathlib.Tactic.Ring

/-!
# Finite-sample inference for a prespecified DiD comparison

Draw fixed positive numbers of whole panel units independently with replacement
from the two conditional cohort laws. The two dates for a unit can be dependent.
The estimator is a difference of sample means of changes. Its expectation is the
population contrast even when untreated trends differ. Identifying the ATT requires
the economic assumptions of `did_eq_att`.

For changes in a prespecified interval [L, U] in both cohorts, the two-sided
Hoeffding radius is (U - L) √((1/m + 1/n) log(2/α) / 2). Here m and n count
independent draws from the target and control. The guarantee is pointwise for
one fixed window. It does not cover data-selected windows, cross-unit dependence
or ranges estimated from the same data.

## References

Wassily Hoeffding (1963), *Probability Inequalities for Sums of Bounded Random
Variables*, JASA 58(301), 13–30, Theorem 2.
[DOI](https://doi.org/10.1080/01621459.1963.10500830).
The application below uses the weighted bounded-sum inequality for independent draws.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory MathEconLib.Probability
open scoped NNReal

namespace MathEconLib.Examples.Econometrics.StaggeredDiD

variable {Ω : Type*} [Fintype Ω] {D : Panel Ω} {w : Window}

/-- Fixed sample sizes and positive population masses for the two selected cohorts. -/
structure SamplePlan (D : Panel Ω) (w : Window) where
  m : ℕ
  n : ℕ
  hm : 0 < m
  hn : 0 < n
  hg : 0 < D.law.probEvent {i | D.cohort i = some w.g}
  hc : 0 < D.law.probEvent {i | D.cohort i = w.control}

namespace SamplePlan

variable (P : SamplePlan D w)

/-- Left indices label target draws, right indices label control draws. -/
abbrev Index := Fin P.m ⊕ Fin P.n

/-- The sampling distribution at each index is the law within its cohort. -/
def draw : P.Index → FinDist Ω :=
  Sum.elim (fun _ ↦ D.law.conditionalOn {i | D.cohort i = some w.g} P.hg)
    (fun _ ↦ D.law.conditionalOn {i | D.cohort i = w.control} P.hc)

/-- Both dates use the same draw, including if the same unit was sampled twice. -/
def estimate (z : P.Index → Ω) : ℝ :=
  (∑ i : Fin P.m, (D.observed w.t - D.observed w.b) (z (.inl i))) / P.m -
    (∑ i : Fin P.n, (D.observed w.t - D.observed w.b) (z (.inr i))) / P.n

/-- The population mean change gap, defined without reference to potential outcomes. -/
def contrast : ℝ :=
  mean D (some w.g) P.hg (D.observed w.t - D.observed w.b) -
    mean D w.control P.hc (D.observed w.t - D.observed w.b)

/-- Squared half-width times the sum of inverse sample sizes. -/
def proxy (L U : ℝ) : ℝ≥0 :=
  (‖U - L‖₊ / 2) ^ 2 * ((P.m : ℝ≥0)⁻¹ + (P.n : ℝ≥0)⁻¹)

private def weight : P.Index → ℝ :=
  Sum.elim (fun _ ↦ (P.m : ℝ)⁻¹) (fun _ ↦ -(P.n : ℝ)⁻¹)

private lemma estimate_eq (z : P.Index → Ω) :
    (∑ i, P.weight i * (D.observed w.t - D.observed w.b) (z i)) = P.estimate z := by
  simp only [estimate, Fintype.sum_sum_type, weight, Sum.elim_inl, Sum.elim_inr,
    ← Finset.mul_sum, div_eq_inv_mul, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]

private lemma center_eq :
    (∑ i, P.weight i * (P.draw i).expect (D.observed w.t - D.observed w.b)) =
      P.contrast := by
  have hm : (P.m : ℝ) ≠ 0 := by exact_mod_cast P.hm.ne'
  have hn : (P.n : ℝ) ≠ 0 := by exact_mod_cast P.hn.ne'
  simp only [contrast, mean, Fintype.sum_sum_type, draw, weight, Sum.elim_inl,
    Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ hm, mul_inv_cancel₀ hn, one_mul,
    sub_eq_add_neg]

private lemma proxy_eq (L U : ℝ) :
    (∑ i, ‖P.weight i‖₊ ^ 2 * (‖U - L‖₊ / 2) ^ 2) = P.proxy L U := by
  have hm : (P.m : ℝ≥0) ≠ 0 := by exact_mod_cast P.hm.ne'
  have hn : (P.n : ℝ≥0) ≠ 0 := by exact_mod_cast P.hn.ne'
  simp only [proxy, Fintype.sum_sum_type, weight, Sum.elim_inl, Sum.elim_inr,
    nnNorm_neg, nnNorm_inv, Real.nnNorm_natCast, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, sq, ← mul_assoc, mul_inv_cancel₀ hm, mul_inv_cancel₀ hn]
  ring

variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- Independent sampling with replacement within the selected cohorts and across them. -/
abbrev samplingLaw : Measure (P.Index → Ω) :=
  Measure.pi (fun i ↦ (P.draw i).toMeasure)

/-- A design-based expectation identity that needs no identifying restrictions. -/
theorem integral_estimate :
    (∫ z, P.estimate z ∂P.samplingLaw) = P.contrast := by
  simpa only [P.estimate_eq, P.center_eq] using
    weighted_integral P.draw (fun _ ↦ D.observed w.t - D.observed w.b) P.weight

/-- The declared bounds need hold only in the two cohorts used by the comparison. -/
theorem subGaussian {L U : ℝ}
    (hb : ∀ i, D.cohort i = some w.g ∨ D.cohort i = w.control →
      (D.observed w.t - D.observed w.b) i ∈ Set.Icc L U) :
    HasSubgaussianMGF (fun z ↦ P.estimate z - P.contrast) (P.proxy L U) P.samplingLaw := by
  have bounds (j : P.Index) : ∀ᵐ i ∂(P.draw j).toMeasure,
      (D.observed w.t - D.observed w.b) i ∈ Set.Icc L U := by
    cases j with
    | inl j =>
      have hg := (Set.to_countable {i | D.cohort i = some w.g}).measurableSet
      rw [draw, Sum.elim_inl, FinDist.toMeasure_conditionalOn _ hg]
      exact ae_cond_of_forall_mem hg (fun i hi ↦ hb i (.inl hi))
    | inr j =>
      have hc := (Set.to_countable {i | D.cohort i = w.control}).measurableSet
      rw [draw, Sum.elim_inr, FinDist.toMeasure_conditionalOn _ hc]
      exact ae_cond_of_forall_mem hc (fun i hi ↦ hb i (.inr hi))
  simpa only [P.estimate_eq, P.center_eq, P.proxy_eq] using
    weighted_subGaussian P.draw (fun _ ↦ D.observed w.t - D.observed w.b)
      P.weight (fun _ ↦ L) (fun _ ↦ U) bounds

/-- The interval covers the observed population contrast under the sampling
assumptions alone, including if the proposed causal interpretation is wrong. -/
theorem contrast_coverage {L U α : ℝ}
    (hb : ∀ i, D.cohort i = some w.g ∨ D.cohort i = w.control →
      (D.observed w.t - D.observed w.b) i ∈ Set.Icc L U)
    (hα : 0 < α) (hα' : α < 1) :
    1 - α ≤ P.samplingLaw.real {z | P.contrast ∈
      Set.Icc (P.estimate z - radius (P.proxy L U) α) (P.estimate z + radius (P.proxy L U) α)} :=
  coverage_ge (measurable_of_finite P.estimate) (P.subGaussian hb) hα hα'

section Identification

variable (consistent : ∀ s, s = w.b ∨ s = w.t → ∀ i,
    D.observed s i = D.potential (D.cohort i) s i)
  (anticipation : ∀ s k i, D.cohort i = some k → s + w.a < k →
    D.potential (some k) s i = D.potential none s i)
  (parallel : mean D (some w.g) P.hg (D.potential none w.t - D.potential none w.b) =
    mean D w.control P.hc (D.potential none w.t - D.potential none w.b))

include consistent anticipation parallel

/-- Sampling and identification together give finite-sample unbiasedness for the ATT. -/
theorem unbiased :
    (∫ z, P.estimate z ∂P.samplingLaw) = effect D (some w.g) P.hg w.t :=
  P.integral_estimate.trans (did_eq_att D w P.hg P.hc consistent anticipation parallel)

/-- The closed interval covers the target cohort ATT with probability at least 1 − α. -/
theorem att_coverage {L U α : ℝ}
    (hb : ∀ i, D.cohort i = some w.g ∨ D.cohort i = w.control →
      (D.observed w.t - D.observed w.b) i ∈ Set.Icc L U)
    (hα : 0 < α) (hα' : α < 1) :
    1 - α ≤ P.samplingLaw.real {z | effect D (some w.g) P.hg w.t ∈
      Set.Icc (P.estimate z - radius (P.proxy L U) α) (P.estimate z + radius (P.proxy L U) α)} := by
  have id : P.contrast = effect D (some w.g) P.hg w.t :=
    did_eq_att D w P.hg P.hc consistent anticipation parallel
  rw [← id]
  exact P.contrast_coverage hb hα hα'

/-- Under the point null, rejecting when the estimate differs from the null value
by more than the confidence radius has type I error at most α. -/
theorem rejection_le {L U α θ : ℝ}
    (hb : ∀ i, D.cohort i = some w.g ∨ D.cohort i = w.control →
      (D.observed w.t - D.observed w.b) i ∈ Set.Icc L U)
    (hα : 0 < α) (hα' : α < 1) (null : effect D (some w.g) P.hg w.t = θ) :
    P.samplingLaw.real {z | radius (P.proxy L U) α < |P.estimate z - θ|} ≤ α := by
  have id : P.contrast = θ :=
    Eq.trans (did_eq_att D w P.hg P.hc consistent anticipation parallel) null
  rw [← id]
  exact noncoverage_le (P.subGaussian hb) hα hα'

end Identification

end SamplePlan

end MathEconLib.Examples.Econometrics.StaggeredDiD
