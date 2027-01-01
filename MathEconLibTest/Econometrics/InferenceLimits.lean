/-
Copyright (c) 2026 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji, Bo Cowgill
-/
module

import MathEconLibExamples.Econometrics.InferenceLimits
import MathEconLibExamples.Econometrics.LinearIdentification
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.NormNum

/-!
# Applications of the limits on inference

These applications check that the hypotheses can be met, that the constant `2 * α` in the diameter
bound cannot be improved, and that the bound on estimation error is attained. The remaining sections
apply the general results to a concrete coefficient, to independent normal estimates, to a
regression discontinuity design with normal running variables, and to intervals centered at a
difference in means or at a sample mean.
-/

-- This module only contains `example`s and private lemmas, which are never public.
set_option linter.privateModule false

open Filter MeasureTheory ProbabilityTheory Set
open MathEconLib.Statistics MathEconLib.Examples.Econometrics.InferenceLimits
open MathEconLib.Examples.Econometrics.LinearIdentification (moments)
open scoped ContDiff ENNReal

namespace MathEconLibTest.Econometrics.InferenceLimits

/-! ### Sharpness of the diameter bound -/

/-- Three outcomes. The first two have probability `a` each. -/
private noncomputable def threeLaw (a : ℝ) : Measure (Fin 3) :=
  ENNReal.ofReal a • Measure.dirac 0 + ENNReal.ofReal a • Measure.dirac 1 +
    ENNReal.ofReal (1 - 2 * a) • Measure.dirac 2

/-- The first two outcomes report only one of the targets `0` and `1`. The third reports both. -/
private def report : Fin 3 → Set ℝ := ![{0}, {1}, {0, 1}]

private theorem isProbabilityMeasure_threeLaw {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1 / 2) :
    IsProbabilityMeasure (threeLaw a) := by
  refine ⟨?_⟩
  simp only [threeLaw, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h0 h0, ← ENNReal.ofReal_add (by linarith) (by linarith)]
  norm_num [← two_mul]

/-- Each target is missed with probability `a`. -/
private theorem report_miss {a : ℝ} (h0 : 0 ≤ a) (t : ℝ) (ht : t ∈ ({0, 1} : Set ℝ)) :
    (threeLaw a).real {x | t ∉ report x} = a := by
  rcases ht with rfl | rfl <;>
    simp [threeLaw, report, measureReal_def, indicator, h0]

/-- The report has a smaller diameter than the set of targets with probability exactly `2 * a`, so
the bound is attained at every failure probability `a ≤ 1 / 2`. -/
private theorem report_ediam {a : ℝ} (h0 : 0 ≤ a) :
    (threeLaw a).real {x | Metric.ediam (report x) < Metric.ediam ({0, 1} : Set ℝ)} = 2 * a := by
  have h : ENNReal.ofReal a + ENNReal.ofReal a = ENNReal.ofReal (2 * a) := by
    rw [← ENNReal.ofReal_add h0 h0, two_mul]
  simp [threeLaw, report, measureReal_def, indicator, Metric.ediam_pair, h, h0]

/-- At `a = 0.05`, each target is covered with probability 95%, and the diameter is too small with
probability 10%, which is the largest value that the general bound allows. -/
example : (threeLaw 0.05).real {x | Metric.ediam (report x) < Metric.ediam ({0, 1} : Set ℝ)} =
      0.1 ∧
    (threeLaw 0.05).real {x | Metric.ediam (report x) < Metric.ediam ({0, 1} : Set ℝ)} ≤
      2 * 0.05 := by
  have := isProbabilityMeasure_threeLaw (a := 0.05) (by norm_num) (by norm_num)
  exact ⟨by rw [report_ediam (by norm_num)]; norm_num,
    measureReal_ediam_lt_ediam_le (by norm_num) fun t ht ↦ (report_miss (by norm_num) t ht).le⟩

/-! ### Sharpness of simultaneous interval coverage -/

/-- The first two outcomes report overlapping halves of the feasible interval. The third reports
the entire interval. -/
private noncomputable def intervalReport : Fin 3 → Set ℝ := ![Icc 0 (1 / 2), Icc (1 / 2) 1, Icc 0 1]

private theorem intervalReport_miss_le {a : ℝ} (h0 : 0 ≤ a) [IsProbabilityMeasure (threeLaw a)]
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (threeLaw a).real {x | t ∉ intervalReport x} ≤ a := by
  rcases le_or_gt t (1 / 2) with h | h
  · have hsub : {x | t ∉ intervalReport x} ⊆ ({1} : Set (Fin 3)) := by
      intro x hx
      fin_cases x <;> simp_all [intervalReport, mem_Icc]
    exact (measureReal_mono hsub).trans_eq (by simp [threeLaw, measureReal_def, indicator, h0])
  · have hsub : {x | t ∉ intervalReport x} ⊆ ({0} : Set (Fin 3)) := by
      intro x hx
      fin_cases x <;> simp_all [intervalReport, mem_Icc]
      linarith
    exact (measureReal_mono hsub).trans_eq (by simp [threeLaw, measureReal_def, indicator, h0])

private theorem intervalReport_cover {a : ℝ} (h1 : a ≤ 1 / 2) :
    (threeLaw a).real {x | Icc (0 : ℝ) 1 ⊆ intervalReport x} = 1 - 2 * a := by
  have hfull : {x | Icc (0 : ℝ) 1 ⊆ intervalReport x} = ({2} : Set (Fin 3)) := by
    ext x
    fin_cases x <;> norm_num [intervalReport, Icc_subset_Icc_iff]
  rw [hfull]
  simp [threeLaw, measureReal_def, indicator, show 0 ≤ 1 - 2 * a by linarith]

/-- At a common sampling law compatible with every target in `[0, 1]`, this report covers each
target with probability at least `1 - a`. It covers the whole interval with probability exactly
`1 - 2 * a`, attaining the guarantee for closed interval reports. -/
example {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1 / 2) :
    let targets := MathEconLib.Identification.identifiedSet (Icc (0 : ℝ) 1) (fun _ ↦ ()) id ()
    (∀ t ∈ targets, (threeLaw a).real {x | t ∉ intervalReport x} ≤ a) ∧
    (threeLaw a).real {x | targets ⊆ intervalReport x} = 1 - 2 * a ∧
    ∃ F ⊆ {x | targets ⊆ intervalReport x}, MeasurableSet F ∧
      1 - 2 * a ≤ (threeLaw a).real F := by
  have htargets :
      MathEconLib.Identification.identifiedSet (Icc (0 : ℝ) 1) (fun _ ↦ ()) id () = Icc 0 1 := by
    ext t
    rw [MathEconLib.Identification.mem_identifiedSet]
    exact ⟨fun ⟨_, hm, _, heq⟩ ↦ heq ▸ hm, fun ht ↦ ⟨t, ht, rfl, rfl⟩⟩
  dsimp only
  rw [htargets]
  have := isProbabilityMeasure_threeLaw h0 h1
  have hmiss (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := intervalReport_miss_le h0 ht
  refine ⟨hmiss, intervalReport_cover h1, ?_⟩
  refine exists_measurableSet_Icc_subset_of_tendsto
    (P := fun _ ↦ threeLaw a) (Q := fun _ ↦ threeLaw a)
    (τ := fun _ ↦ 0) (σ := fun _ ↦ 1) (fun _ _ ↦ tendsto_const_nhds)
    (fun _ _ ↦ tendsto_const_nhds) tendsto_const_nhds tendsto_const_nhds ?_ ?_
    (fun _ ↦ hmiss 0 (by norm_num)) (fun _ ↦ hmiss 1 (by norm_num))
  · intro x
    fin_cases x <;> simp [intervalReport, isClosed_Icc]
  · intro x
    fin_cases x <;> simpa [intervalReport] using ordConnected_Icc

/-! ### Sharpness of the bound on estimation error -/

/-- Two outcomes. The first has probability `p`. -/
private noncomputable def twoLaw (p : ℝ) : Measure (Fin 2) :=
  ENNReal.ofReal p • Measure.dirac 0 + ENNReal.ofReal (1 - p) • Measure.dirac 1

private theorem isProbabilityMeasure_twoLaw {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    IsProbabilityMeasure (twoLaw p) := by
  refine ⟨?_⟩
  simp only [twoLaw, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h0 (by linarith)]
  norm_num

private theorem twoLaw_real {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (A : Set (Fin 2)) :
    (twoLaw p).real A = p * A.indicator 1 0 + (1 - p) * A.indicator 1 1 := by
  by_cases h : (0 : Fin 2) ∈ A <;> by_cases h' : (1 : Fin 2) ∈ A <;>
    simp [twoLaw, measureReal_def, h, h', h0, h1, ENNReal.toReal_add]

/-- The estimator that reports the target `0` after the first outcome and `2` after the second. -/
private def twoPoint : Fin 2 → ℝ := ![0, 2]

/-- The laws with first probabilities `(1 + d) / 2` and `(1 - d) / 2` differ by at most `d` on every
event and by exactly `d` on the first outcome. For the targets `0` and `2`, the error of `twoPoint`
is at least half the distance between the targets with probability exactly `(1 - d) / 2` under each
law. -/
private theorem twoPoint_error {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 1) :
    (∀ A, MeasurableSet A → (twoLaw ((1 + d) / 2)).real A ≤ (twoLaw ((1 - d) / 2)).real A + d) ∧
    (twoLaw ((1 + d) / 2)).real {0} = (twoLaw ((1 - d) / 2)).real {0} + d ∧
    (twoLaw ((1 + d) / 2)).real {x | dist (0 : ℝ) 2 / 2 ≤ dist (twoPoint x) 0} = (1 - d) / 2 ∧
    (twoLaw ((1 - d) / 2)).real {x | dist (0 : ℝ) 2 / 2 ≤ dist (twoPoint x) 2} = (1 - d) / 2 := by
  have hP := twoLaw_real (p := (1 + d) / 2) (by linarith) (by linarith)
  have hQ := twoLaw_real (p := (1 - d) / 2) (by linarith) (by linarith)
  refine ⟨fun A _ ↦ ?_, ?_, ?_, ?_⟩
  · rw [hP, hQ]
    by_cases h : (0 : Fin 2) ∈ A <;> by_cases h' : (1 : Fin 2) ∈ A <;> simp [h, h'] <;> linarith
  · rw [hP, hQ]
    simp
    ring
  · rw [hP]
    norm_num [twoPoint, indicator, Real.dist_eq]
    ring
  · rw [hQ]
    simp [twoPoint, indicator, Real.dist_eq]

/-- The bound on estimation error applies to these laws, and it is attained at every `d` from `0` to
`1`. -/
example {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 1) :
    let total := (twoLaw ((1 + d) / 2)).real {x | dist (0 : ℝ) 2 / 2 ≤ dist (twoPoint x) 0} +
      (twoLaw ((1 - d) / 2)).real {x | dist (0 : ℝ) 2 / 2 ≤ dist (twoPoint x) 2} + d
    1 ≤ total ∧ total = 1 := by
  have := isProbabilityMeasure_twoLaw (p := (1 + d) / 2) (by linarith) (by linarith)
  obtain ⟨h, -, hP, hQ⟩ := twoPoint_error h0 h1
  refine ⟨one_le_measureReal_half_dist_le_add h twoPoint 0 2, ?_⟩
  rw [hP, hQ]
  ring

/-! ### A coefficient that is not identified -/

/-- Two moments of three coefficients do not identify the first coefficient, so any region that
always covers it is bounded with probability at most `α`. -/
example {X : Type*} [MeasurableSpace X] {law : ℝ × ℝ → Measure X}
    [∀ p, IsProbabilityMeasure (law p)] {C : X → Set ℝ} {α : ℝ}
    (hC : ∀ b, (law (moments b)).real {x | b.1 ∉ C x} ≤ α) (b : ℝ × ℝ × ℝ) :
    (law (moments b)).real {x | Bornology.IsBounded (C x)} ≤ α := by
  refine linear_isBounded_le (L := LinearMap.fst ℝ ℝ (ℝ × ℝ)) (fun h ↦ ?_) hC b
  have hk : ((1, -1, 1) : ℝ × ℝ × ℝ) ∈ moments.ker := by
    simp [LinearMap.mem_ker, moments]
  simpa using LinearMap.mem_ker.mp (h hk)

/-! ### Normal estimates with one instrument -/

/-- Density of two independent standard normal errors. -/
private noncomputable def normalErrors (z : (Unit → ℝ) × (Unit → ℝ)) : ℝ≥0∞ :=
  gaussianPDF 0 1 (z.1 ()) * gaussianPDF 0 1 (z.2 ())

private theorem lintegral_normalErrors : ∫⁻ z, normalErrors z = 1 := by
  have h : ∫⁻ x : Unit → ℝ, gaussianPDF 0 1 (x ()) = 1 := by
    rw [← lintegral_gaussianPDF_eq_one 0 one_ne_zero]
    exact (volume_preserving_funUnique Unit ℝ).lintegral_comp (measurable_gaussianPDF 0 1)
  have hm : Measurable fun x : Unit → ℝ ↦ gaussianPDF 0 1 (x ()) :=
    (measurable_gaussianPDF 0 1).comp (measurable_pi_apply ())
  simp only [normalErrors]
  rw [Measure.volume_eq_prod, lintegral_prod_mul hm.aemeasurable hm.aemeasurable, h, one_mul]

/-- With independent standard normal errors, no region with positive confidence is almost surely
bounded, even at a first stage of 100 standard errors. -/
example {C : (Unit → ℝ) × (Unit → ℝ) → Set ℝ} {α : ℝ} (hα : α < 1)
    (hC : ∀ (β : ℝ) (π : Unit → ℝ), π ≠ 0 →
      (estimateLaw normalErrors (β • π) π).real {z | β ∉ C z} ≤ α) :
    ∃ F ⊆ {z | ¬ Bornology.IsBounded (C z)},
      MeasurableSet F ∧ 0 < (estimateLaw normalErrors 0 fun _ ↦ 100).real F := by
  refine weakIV_unbounded_pos ?_ (fun z ↦ ?_) lintegral_normalErrors hα hC _ _
  · have hc : Continuous (gaussianPDF 0 1) := by
      unfold gaussianPDF gaussianPDFReal
      exact ENNReal.continuous_ofReal.comp (by fun_prop)
    exact (hc.comp (by fun_prop)).ennreal_mul (hc.comp (by fun_prop))
      (fun _ ↦ .inr ENNReal.ofReal_ne_top) fun _ ↦ .inr ENNReal.ofReal_ne_top
  · exact mul_ne_zero (gaussianPDF_pos _ one_ne_zero _).ne' (gaussianPDF_pos _ one_ne_zero _).ne'

/-! ### Regression discontinuity with normal running variables and errors -/

/-- With independent standard normal running variables and errors and cutoff zero, the region for
the jump is bounded with probability at most `α` even when both location functions are zero. -/
example {n : ℕ} {C : (Fin n → ℝ × ℝ) → Set ℝ} {α : ℝ}
    (hC : ∀ g₀ g₁ : ℝ → ℝ, ContDiff ℝ ∞ g₀ → ContDiff ℝ ∞ g₁ →
      ((Measure.pi fun _ ↦ (gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (rdSample 0 g₀ g₁)).real {x | g₁ 0 - g₀ 0 ∉ C x} ≤ α) :
    ((Measure.pi fun _ ↦ (gaussianReal 0 1).prod (gaussianReal 0 1)).map
      (rdSample 0 (fun _ ↦ 0) fun _ ↦ 0)).real {x | Bornology.IsBounded (C x)} ≤ α := by
  refine rd_isBounded_le (fun i ↦ ?_) hC contDiff_const contDiff_const
  have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  refine Measure.pi_eval_preimage_null (fun _ : Fin n ↦ (gaussianReal 0 1).prod (gaussianReal 0 1))
    (i := i) (s := {p : ℝ × ℝ | p.1 = 0}) ?_
  rw [show {p : ℝ × ℝ | p.1 = 0} = {0} ×ˢ univ by ext; simp, Measure.prod_prod]
  simp

/-! ### Average treatment effects and means -/

/-- In a randomized experiment, an interval of any computed half-width around the difference in
means does not have 95% coverage for all outcome laws with finite means. -/
example (n k : ℕ) (w : (Fin n → ℝ) × (Fin k → ℝ) → ℝ) :
    ¬ ∀ P₁ P₀ : Measure ℝ, IsProbabilityMeasure P₁ → IsProbabilityMeasure P₀ →
      Integrable id P₁ → Integrable id P₀ →
      ((Measure.pi fun _ : Fin n ↦ P₁).prod (Measure.pi fun _ : Fin k ↦ P₀)).real
        {x | ∫ y, y ∂P₁ - ∫ y, y ∂P₀ ∉
          Metric.closedBall ((∑ i, x.1 i) / n - (∑ i, x.2 i) / k) (w x)} ≤ 0.05 := by
  intro hC
  have h0 : Integrable id (Measure.dirac (0 : ℝ)) := integrable_dirac (by simp)
  have h := ate_isBounded_le hC (Measure.dirac 0) (Measure.dirac 0) h0 h0
  simp only [Metric.isBounded_closedBall, ofPred_true, probReal_univ] at h
  norm_num at h

/-- The bound on bounded regions gives an ordinary probability of an unbounded region, through a
measurable event, although the region itself need not be measurable. -/
example {n : ℕ} {C : (Fin n → ℝ) → Set ℝ} {α : ℝ}
    (hC : ∀ P : Measure ℝ, IsProbabilityMeasure P → Integrable id P →
      (Measure.pi fun _ : Fin n ↦ P).real {x | ∫ y, y ∂P ∉ C x} ≤ α)
    (P : Measure ℝ) [IsProbabilityMeasure P] (hP : Integrable id P) :
    ∃ F ⊆ {x | ¬ Bornology.IsBounded (C x)},
      MeasurableSet F ∧ 1 - α ≤ (Measure.pi fun _ : Fin n ↦ P).real F :=
  exists_measurableSet_subset_compl (mean_isBounded_le hC P hP)

/-- Whatever half-width `w` is computed from the sample, an interval centered at the sample mean
misses the true mean with probability above 99% under some law with a finite mean. -/
example (n : ℕ) (w : (Fin n → ℝ) → ℝ) :
    ∃ P : Measure ℝ, IsProbabilityMeasure P ∧ Integrable id P ∧
      0.99 < (Measure.pi fun _ : Fin n ↦ P).real
        {x | ∫ y, y ∂P ∉ Metric.closedBall ((∑ i, x i) / n) (w x)} :=
  exists_lt_mean_notMem (fun _ ↦ Metric.isBounded_closedBall) (by norm_num)

end MathEconLibTest.Econometrics.InferenceLimits
