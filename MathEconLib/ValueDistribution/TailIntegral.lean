/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.ValueDistribution.Demand
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Tail-Integral Identity for Value Distributions

For a value law supported on `[a, ∞)`, the expected cumulative weight
`∫ value, (∫ cutoff in a..value, q cutoff) ∂D` equals the integral of
`q cutoff * D.probAtLeast cutoff` over `(a, ∞)`. The half-line theorem assumes
that the cumulative weight is integrable under the value law. On a bounded
support interval, local integrability of the nonnegative weight already gives
this bound.

Both statements use the closed upper tail and apply to laws with atoms.
-/

namespace MathEconLib

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace ValueDistribution

/-- The real-valued demand API converts back to the underlying finite measure
of the closed upper tail. -/
private theorem ofReal_probAtLeast
    (D : ValueDistribution) (cutoff : ℝ) :
    ENNReal.ofReal (D.probAtLeast cutoff) =
      (D : Measure ℝ) (Ici cutoff) := by
  rw [probAtLeast, ProbabilityMeasure.coeFn_def]
  simp [ENNReal.coe_toNNReal
    (measure_ne_top (D : Measure ℝ) (Ici cutoff))]

/-- For a law supported almost surely on `[a, ∞)`, the expected cumulative weight from
`a` to the realized value equals its integral against the closed upper tail. The weight
is measurable, interval integrable from `a` to each larger cutoff, and nonnegative above `a`.
If the cumulative weight is integrable under the law, then so is the weighted tail. -/
theorem integral_intervalIntegral_eq_integral_mul_probAtLeast_Ioi
    (D : ValueDistribution) {a : ℝ} {q : ℝ → ℝ}
    (hsupport : ∀ᵐ value ∂(D : Measure ℝ), value ∈ Ici a)
    (hq : Measurable q) (hq_integrable : ∀ cutoff > a, IntervalIntegrable q volume a cutoff)
    (hq_nonneg : ∀ cutoff > a, 0 ≤ q cutoff)
    (hcumulative : Integrable (fun value ↦ ∫ cutoff in a..value, q cutoff) (D : Measure ℝ)) :
    IntegrableOn (fun cutoff ↦ q cutoff * D.probAtLeast cutoff) (Ioi a) ∧
      (∫ value, (∫ cutoff in a..value, q cutoff) ∂(D : Measure ℝ)) =
        ∫ cutoff in Ioi a, q cutoff * D.probAtLeast cutoff := by
  have hshift_nonneg : 0 ≤ᵐ[(D : Measure ℝ)] fun value ↦ value - a := by
    filter_upwards [hsupport] with value hvalue using sub_nonneg.mpr hvalue
  have hshift_weight_nonneg : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun cutoff ↦ q (cutoff + a) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with cutoff hcutoff
    exact hq_nonneg _ (lt_add_of_pos_left a hcutoff)
  have hlayer := lintegral_comp_eq_lintegral_meas_le_mul (D : Measure ℝ)
    hshift_nonneg (measurable_id.sub_const a).aemeasurable
    (fun cutoff hcutoff ↦
      (IntervalIntegrable.comp_add_right_iff (a := 0) (b := cutoff) (c := a)).mpr (by
        simpa only [zero_add] using
          hq_integrable (cutoff + a) (lt_add_of_pos_left a hcutoff)))
    hshift_weight_nonneg
  have htail_meas : Measurable (fun cutoff ↦ q cutoff * D.probAtLeast cutoff) :=
    hq.mul D.antitone_probAtLeast.measurable
  have hlintegral :
      (∫⁻ value, ENNReal.ofReal (∫ cutoff in a..value, q cutoff) ∂(D : Measure ℝ)) =
        ∫⁻ cutoff in Ioi a, ENNReal.ofReal (q cutoff * D.probAtLeast cutoff) := by
    calc
      _ = ∫⁻ value,
          ENNReal.ofReal (∫ cutoff in 0..(value - a), q (cutoff + a)) ∂(D : Measure ℝ) := by
        simp_rw [intervalIntegral.integral_comp_add_right, zero_add, sub_add_cancel]
      _ = ∫⁻ cutoff in Ioi 0,
          (D : Measure ℝ) {value | cutoff ≤ value - a} * ENNReal.ofReal (q (cutoff + a)) :=
        hlayer
      _ = ∫⁻ cutoff in Ioi 0, ENNReal.ofReal (q (cutoff + a) * D.probAtLeast (cutoff + a)) := by
        apply setLIntegral_congr_fun measurableSet_Ioi
        intro cutoff hcutoff
        change (D : Measure ℝ) {value | cutoff ≤ value - a} * ENNReal.ofReal (q (cutoff + a)) =
          ENNReal.ofReal (q (cutoff + a) * D.probAtLeast (cutoff + a))
        have hset : {value | cutoff ≤ value - a} = Ici (cutoff + a) := by
          ext value
          change cutoff ≤ value - a ↔ cutoff + a ≤ value
          exact le_sub_iff_add_le
        rw [hset, ENNReal.ofReal_mul (hq_nonneg _ (lt_add_of_pos_left a hcutoff)),
          ofReal_probAtLeast, mul_comm]
      _ = ∫⁻ cutoff in Ioi a, ENNReal.ofReal (q cutoff * D.probAtLeast cutoff) := by
        have hpreimage : (fun cutoff : ℝ ↦ cutoff + a) ⁻¹' Ioi a = Ioi 0 := by
          ext cutoff
          simp
        rw [← hpreimage]
        exact (measurePreserving_add_right volume a).setLIntegral_comp_preimage
          measurableSet_Ioi htail_meas.ennreal_ofReal
  have hcumulative_nonneg :
      0 ≤ᵐ[(D : Measure ℝ)] fun value ↦ ∫ cutoff in a..value, q cutoff := by
    filter_upwards [hsupport] with value hvalue
    rw [intervalIntegral.integral_of_le hvalue]
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with cutoff hcutoff
    exact hq_nonneg cutoff hcutoff.1
  have htail_nonneg :
      0 ≤ᵐ[volume.restrict (Ioi a)] fun cutoff ↦ q cutoff * D.probAtLeast cutoff := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with cutoff hcutoff
    exact mul_nonneg (hq_nonneg cutoff hcutoff) (D.probAtLeast_nonneg cutoff)
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable htail_meas.aestronglyMeasurable
    htail_nonneg).mp ?_, ?_⟩
  · rw [← hlintegral]
    exact hcumulative.lintegral_lt_top.ne
  · rw [integral_eq_lintegral_of_nonneg_ae hcumulative_nonneg hcumulative.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae htail_nonneg htail_meas.aestronglyMeasurable, hlintegral]

/-- **Tail-integral identity.** The expected cumulative quantity below a
random value equals the interval integral of that quantity weighted by the
closed upper-tail probability.

This density-free form is valid for continuous, discrete, and mixed value
distributions. -/
theorem integral_intervalIntegral_eq_integral_mul_probAtLeast
    (D : ValueDistribution) {lower upper : ℝ}
    (horder : lower ≤ upper)
    (hsupport : D.IsSupportedOnInterval lower upper)
    {q : ℝ → ℝ}
    (hq_measurable : Measurable q)
    (hq_integrable : IntervalIntegrable q volume lower upper)
    (hq_nonneg : ∀ cutoff ∈ Icc lower upper, 0 ≤ q cutoff) :
    (∫ value, (∫ cutoff in lower..value, q cutoff) ∂D) =
      ∫ cutoff in lower..upper,
        q cutoff * D.probAtLeast cutoff := by
  let qRestricted := (Ioc lower upper).indicator q
  have hmeasurable : Measurable qRestricted := hq_measurable.indicator measurableSet_Ioc
  have hintegrable : Integrable qRestricted (volume : Measure ℝ) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le horder).mp hq_integrable).integrable_indicator
      measurableSet_Ioc
  have hnonneg (t : ℝ) : 0 ≤ qRestricted t := by
    by_cases ht : t ∈ Ioc lower upper
    · change 0 ≤ (Ioc lower upper).indicator q t
      rw [indicator_of_mem ht q]
      exact hq_nonneg t ⟨ht.1.le, ht.2⟩
    · simp [qRestricted, ht]
  have hcontinuous : Continuous (fun v ↦ ∫ t in lower..v, qRestricted t) :=
    hintegrable.continuous_primitive lower
  have hcumulative : Integrable (fun v ↦ ∫ t in lower..v, qRestricted t) (D : Measure ℝ) := by
    apply Integrable.of_bound hcontinuous.measurable.aestronglyMeasurable (∫ t, qRestricted t)
    filter_upwards [hsupport] with v hv
    rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg hv.1 (fun t _ ↦ hnonneg t)),
      intervalIntegral.integral_of_le hv.1]
    exact setIntegral_le_integral hintegrable (Filter.Eventually.of_forall hnonneg)
  have hprimitive_ae : (fun v ↦ ∫ t in lower..v, q t) =ᵐ[(D : Measure ℝ)]
      fun v ↦ ∫ t in lower..v, qRestricted t := by
    filter_upwards [hsupport] with v hv
    simp only [intervalIntegral.integral_of_le hv.1]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    have ht' : t ∈ Ioc lower upper := ⟨ht.1, ht.2.trans hv.2⟩
    exact (indicator_of_mem ht' q).symm
  rw [integral_congr_ae hprimitive_ae,
    (D.integral_intervalIntegral_eq_integral_mul_probAtLeast_Ioi
      (hsupport.mono fun _ hv ↦ hv.1) hmeasurable
      (fun _ _ ↦ hintegrable.intervalIntegrable) (fun cutoff _ ↦ hnonneg cutoff) hcumulative).2,
    intervalIntegral.integral_of_le horder,
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
      Ioc_subset_Ioi_self]
  · apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    change qRestricted t * D.probAtLeast t = q t * D.probAtLeast t
    rw [show qRestricted t = q t from indicator_of_mem ht q]
  · refine Filter.Eventually.of_forall fun t ht ↦ ?_
    change qRestricted t * D.probAtLeast t = 0
    simp [qRestricted, ht.2]

end ValueDistribution

end

end MathEconLib
