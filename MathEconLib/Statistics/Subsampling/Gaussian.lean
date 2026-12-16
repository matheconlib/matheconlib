/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Statistics.Subsampling.Centered
public import MathEconLib.Statistics.Subsampling.Continuous
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Centered subsampling intervals with an absolute Gaussian limit

Any measurable estimator whose square-root normalized absolute error has a
nondegenerate absolute Gaussian limit satisfies centered subsampling coverage.
The Gaussian law supplies quantile regularity, and a vanishing sampling fraction
supplies the scale ratio. Establishing the estimator's weak limit is the client's
responsibility; no central limit theorem is imported here.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

namespace MathEconLib.Statistics.Subsampling

/-- The absolute value of a centered Gaussian with variance `v`. -/
def absoluteGaussian (v : ℝ≥0) : ProbabilityMeasure ℝ :=
  ⟨(gaussianReal 0 v).map abs,
    (Measure.isProbabilityMeasure_map_iff continuous_abs.measurable.aemeasurable).2 inferInstance⟩

/-- An absolute Gaussian of nonzero variance assigns zero mass to every singleton. -/
theorem nullSingletonClass_absoluteGaussian {v : ℝ≥0} (hv : v ≠ 0) :
    NullSingletonClass (absoluteGaussian v : Measure ℝ) := by
  let : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv
  constructor
  intro x
  change (gaussianReal 0 v).map abs {x} = 0
  rw [Measure.map_apply continuous_abs.measurable (measurableSet_singleton x)]
  apply measure_mono_null (t := {x, -x})
  · intro y hy
    change |y| = x at hy
    by_cases hy0 : 0 ≤ y
    · exact Or.inl ((abs_of_nonneg hy0).symm.trans hy)
    · have heq : y = -x := by rw [abs_of_neg (lt_of_not_ge hy0)] at hy; linarith
      simp [heq]
  · exact (Set.toFinite _).measure_zero _

/-- Square-root normalization is positive at every sufficiently large size. -/
theorem sqrt_scale_pos : ∀ᶠ n : ℕ in atTop, 0 < Real.sqrt (n : ℝ) := by
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact Real.sqrt_pos.2 (by exact_mod_cast hn)

/-- A vanishing sampling fraction gives a vanishing square-root scale ratio. -/
theorem sqrt_scale_ratio {b : ℕ → ℕ}
    (h : Tendsto (fun n => (b n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => Real.sqrt (b n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_div (Nat.cast_nonneg _)] using
    Real.continuous_sqrt.continuousAt.tendsto.comp h

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

/-- An absolute Gaussian limit with positive variance gives centered subsampling
coverage for any measurable estimator under square-root normalization. -/
theorem sqrt_gaussian_interval_coverage (P : Sample Ω E)
    (estimate : (n : ℕ) → (Fin n → E) → ℝ)
    (hmeas : ∀ n, Measurable (estimate n)) (θ : ℝ)
    {b : ℕ → ℕ} (hb : BlockRate b) {v : ℝ≥0} (hv : 0 < v)
    (hweak : Tendsto (rootLaw P
      (absoluteRoot estimate (fun n => Real.sqrt (n : ℝ)) θ)
      (measurable_absoluteRoot estimate hmeas _ _)) atTop (𝓝 (absoluteGaussian v)))
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      p - ε ≤ P.μ.real {ω | |estimate n (P.data n ω) - θ| ≤
        centeredRadius P estimate (fun k => Real.sqrt (k : ℝ)) n (b n) p ω} := by
  let : NullSingletonClass (absoluteGaussian v : Measure ℝ) :=
    nullSingletonClass_absoluteGaussian (ne_of_gt hv)
  obtain ⟨q, hq, hcont⟩ := exists_continuous_crossing (absoluteGaussian v) hp0 hp1
  exact centered_interval_coverage P estimate hmeas _ θ hb sqrt_scale_pos
    (sqrt_scale_ratio hb.small) _ hweak hp0 hp1 hq hcont

end MathEconLib.Statistics.Subsampling
