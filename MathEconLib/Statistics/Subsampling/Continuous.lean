/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module


public import MathEconLib.Statistics.Subsampling.Threshold

/-! # Continuity at a quantile from zero mass at the crossing -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace MathEconLib.Statistics.Subsampling

/-- An atom away from the crossing causes no problem. Only the singleton
at the point of interest needs to have zero mass. -/
theorem continuous_cdf_at_of_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {q : ℝ} (h : μ {q} = 0) :
    ContinuousAt (fun x : ℝ => μ.real (Iic x)) q := by
  rw [← measure_cdf μ, (cdf μ).measure_singleton, ENNReal.ofReal_eq_zero] at h
  have hl := le_antisymm ((monotone_cdf μ).leftLim_le (le_refl q)) (sub_nonpos.mp h)
  have hr := (monotone_cdf μ).continuousWithinAt_Ioi_iff_rightLim_eq.1
    (((cdf μ).right_continuous q).mono Ioi_subset_Ici_self)
  have hc := (monotone_cdf μ).continuousAt_iff_leftLim_eq_rightLim.2 (hl.trans hr.symm)
  simpa only [← cdf_eq_real] using hc

/-- An atomless real-valued limit supplies both quantile conditions at
every interior coverage level. Strict increase of the CDF is unnecessary. -/
theorem exists_continuous_crossing (F : ProbabilityMeasure ℝ)
    [NullSingletonClass (F : Measure ℝ)] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ q, IsLeast {x : ℝ | p ≤ (F : Measure ℝ).real (Iic x)} q ∧
      ContinuousAt (fun x : ℝ => (F : Measure ℝ).real (Iic x)) q := by
  obtain ⟨q, _, hq⟩ := exists_least_threshold (F : Measure ℝ) hp0 hp1
  exact ⟨q, hq, continuous_cdf_at_of_zero _ (measure_singleton q)⟩

end MathEconLib.Statistics.Subsampling
