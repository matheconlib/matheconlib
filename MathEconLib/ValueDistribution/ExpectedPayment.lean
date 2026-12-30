/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.SingleParameter.Payment
public import MathEconLib.ValueDistribution.Density
public import MathEconLib.ValueDistribution.SingleParameter
public import MathEconLib.ValueDistribution.TailIntegral
public import MathEconLib.ValueDistribution.VirtualValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Order.Interval.Set.ProjIcc

/-!
# Expected Payment and Virtual Surplus

This file combines the single-parameter payment identity with the
distributional tail-integral identity. The density-free theorem is primary;
virtual-surplus formulas follow under absolute continuity.

The proof uses a private clamped extension of the induced allocation. Under
envelope incentive compatibility, the allocation is monotone on the problem's
type interval. Clamping its argument to that interval produces a globally
monotone, hence measurable, function without imposing any restriction on the
problem's behavior at off-support types.
-/

namespace MathEconLib

@[expose] public section

open MeasureTheory ProbabilityTheory Set

universe u

namespace ValueDistribution

/-- Extend the induced allocation by holding it constant outside the type
interval. This is private analytic infrastructure for distributional proofs. -/
private noncomputable def clampedAllocation
    {Action : Type u} (P : SingleParameterProblem Action)
    (horder : P.lowestType ≤ P.highestType) (value : ℝ) : ℝ :=
  P.q (Set.projIcc P.lowestType P.highestType horder value)

/-- Clamping leaves an allocation unchanged at types inside the interval. -/
private theorem clampedAllocation_eq_of_mem
    {Action : Type u} (P : SingleParameterProblem Action)
    (horder : P.lowestType ≤ P.highestType)
    {value : ℝ} (hvalue : value ∈ P.typeInterval) :
    clampedAllocation P horder value = P.q value := by
  simp [clampedAllocation, Set.projIcc_of_mem horder hvalue]

/-- Envelope IC makes the clamped allocation globally monotone. -/
private theorem monotone_clampedAllocation
    {Action : Type u} (P : SingleParameterProblem Action)
    [SingleParameterProblem.HasEnvelopeIC P]
    (horder : P.lowestType ≤ P.highestType) :
    Monotone (clampedAllocation P horder) := by
  intro lowerValue upperValue hvalues
  unfold clampedAllocation
  exact P.q_monotoneOn
    (Set.projIcc P.lowestType P.highestType horder lowerValue).property
    (Set.projIcc P.lowestType P.highestType horder upperValue).property
    (Set.monotone_projIcc horder hvalues)

/-- The clamped allocation retains the allocation range `[0, 1]`. -/
private theorem clampedAllocation_range
    {Action : Type u} (P : SingleParameterProblem Action)
    (horder : P.lowestType ≤ P.highestType) (value : ℝ) :
    clampedAllocation P horder value ∈ Icc 0 1 :=
  P.q_range (Set.projIcc P.lowestType P.highestType horder value)

/-- The clamped allocation is measurable. -/
private theorem measurable_clampedAllocation
    {Action : Type u} (P : SingleParameterProblem Action)
    [SingleParameterProblem.HasEnvelopeIC P]
    (horder : P.lowestType ≤ P.highestType) :
    Measurable (clampedAllocation P horder) :=
  (monotone_clampedAllocation P horder).measurable

/-- The clamped allocation is integrable under any value distribution. -/
private theorem integrable_clampedAllocation
    {Action : Type u} (D : ValueDistribution)
    (P : SingleParameterProblem Action)
    [SingleParameterProblem.HasEnvelopeIC P]
    (horder : P.lowestType ≤ P.highestType) :
    Integrable (clampedAllocation P horder) (D : Measure ℝ) := by
  apply Integrable.of_bound
    (measurable_clampedAllocation P horder).aestronglyMeasurable 1
  filter_upwards with value
  rw [Real.norm_eq_abs,
    abs_of_nonneg (clampedAllocation_range P horder value).1]
  exact (clampedAllocation_range P horder value).2

/-- Envelope IC supplies interval integrability of the induced allocation. -/
private theorem intervalIntegrable_q
    {Action : Type u} (P : SingleParameterProblem Action)
    [SingleParameterProblem.HasEnvelopeIC P]
    (horder : P.lowestType ≤ P.highestType) :
    IntervalIntegrable P.q volume P.lowestType P.highestType := by
  have hmonotone :
      MonotoneOn P.q (uIcc P.lowestType P.highestType) := by
    simpa [uIcc_of_le horder] using P.q_monotoneOn
  exact hmonotone.intervalIntegrable

/-- Integrable values and bounded allocation give an integrable value-weighted allocation. -/
private theorem integrable_value_mul_of_range
    (D : ValueDistribution) {q : ℝ → ℝ} (hq : Measurable q)
    (hrange : ∀ value, q value ∈ Icc 0 1)
    (hvalue : Integrable (fun value : ℝ ↦ value) (D : Measure ℝ)) :
    Integrable (fun value ↦ value * q value) (D : Measure ℝ) := by
  apply hvalue.mono (measurable_id.mul hq).aestronglyMeasurable
  filter_upwards with value
  simpa [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hrange value).1] using
    mul_le_mul_of_nonneg_left (hrange value).2 (abs_nonneg value)

/-- Bounded support gives a finite first moment. -/
private theorem integrable_value_of_supportedOnInterval
    (D : ValueDistribution) {a b : ℝ} (hsupport : D.IsSupportedOnInterval a b) :
    Integrable (fun value : ℝ ↦ value) (D : Measure ℝ) := by
  apply Integrable.of_bound measurable_id.aestronglyMeasurable (max |a| |b|)
  filter_upwards [hsupport] with value hvalue
  change ‖value‖ ≤ max |a| |b|
  simpa only [Real.norm_eq_abs] using abs_le_max_abs_abs hvalue.1 hvalue.2

/-- On a supported interval endpoint, integrating the clamped allocation is
the same as integrating the original induced allocation. -/
private theorem intervalIntegral_clampedAllocation_eq
    {Action : Type u} (P : SingleParameterProblem Action)
    (horder : P.lowestType ≤ P.highestType)
    {value : ℝ} (hvalue : value ∈ P.typeInterval) :
    (∫ cutoff in P.lowestType..value, clampedAllocation P horder cutoff) =
      ∫ cutoff in P.lowestType..value, P.q cutoff := by
  apply intervalIntegral.integral_congr
  intro cutoff hcutoff
  apply clampedAllocation_eq_of_mem
  rw [uIcc_of_le hvalue.1] at hcutoff
  exact ⟨hcutoff.1, hcutoff.2.trans hvalue.2⟩

/-! ## Density-free expected payment -/

/-- Integrating a cumulative allocation on a half-line exchanges the order of
integration and gives a closed-tail weight. -/
private theorem integral_cumulative_eq_integral_tail_Ioi
    (D : ValueDistribution) {a : ℝ} {q : ℝ → ℝ}
    (hsupport : ∀ᵐ value ∂(D : Measure ℝ), value ∈ Ici a)
    (hq : Monotone q) (hq_nonneg : ∀ cutoff, 0 ≤ q cutoff)
    (hcumulative : Integrable (fun value ↦ ∫ cutoff in a..value, q cutoff) (D : Measure ℝ)) :
    IntegrableOn (fun cutoff ↦ q cutoff * D.probAtLeast cutoff) (Ioi a) ∧
      (∫ value, (∫ cutoff in a..value, q cutoff) ∂(D : Measure ℝ)) =
        ∫ cutoff in Ioi a, q cutoff * D.probAtLeast cutoff := by
  have hshift_nonneg : 0 ≤ᵐ[(D : Measure ℝ)] fun value ↦ value - a := by
    filter_upwards [hsupport] with value hvalue using sub_nonneg.mpr hvalue
  -- Apply layer cake after shifting the lower endpoint to zero.
  have hshift_mono : Monotone (fun cutoff ↦ q (cutoff + a)) :=
    hq.comp (monotone_id.add_const a)
  have hlayer := lintegral_comp_eq_lintegral_meas_le_mul (D : Measure ℝ)
    hshift_nonneg (measurable_id.sub_const a).aemeasurable
    (fun cutoff _ ↦ hshift_mono.intervalIntegrable (a := 0) (b := cutoff))
    (Filter.Eventually.of_forall fun cutoff ↦ hq_nonneg (cutoff + a))
  have htail_meas : Measurable (fun cutoff ↦ q cutoff * D.probAtLeast cutoff) :=
    hq.measurable.mul D.antitone_probAtLeast.measurable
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
        apply lintegral_congr
        intro cutoff
        have hset : {value | cutoff ≤ value - a} = Ici (cutoff + a) := by
          ext value
          exact le_sub_iff_add_le
        rw [hset, ENNReal.ofReal_mul (hq_nonneg _), mul_comm (ENNReal.ofReal (q _))]
        rw [probAtLeast, ProbabilityMeasure.coeFn_def]
        simp [ENNReal.coe_toNNReal (measure_ne_top (D : Measure ℝ) (Ici (cutoff + a)))]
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
    exact intervalIntegral.integral_nonneg hvalue fun cutoff _ ↦ hq_nonneg cutoff
  have htail_nonneg : 0 ≤ᵐ[volume.restrict (Ioi a)] fun cutoff ↦ q cutoff * D.probAtLeast cutoff :=
    Filter.Eventually.of_forall fun cutoff ↦ mul_nonneg (hq_nonneg cutoff) (D.probAtLeast_nonneg _)
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable htail_meas.aestronglyMeasurable
    htail_nonneg).mp ?_, ?_⟩
  · rw [← hlintegral]
    exact hcumulative.lintegral_lt_top.ne
  · rw [integral_eq_lintegral_of_nonneg_ae hcumulative_nonneg hcumulative.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae htail_nonneg htail_meas.aestronglyMeasurable, hlintegral]

/-- **Expected payment on a lower-bounded half-line.** Suppose values are almost surely at least
`a` and have a finite first moment. For a nondecreasing allocation `q` in `[0, 1]` on this
half-line, let `p` satisfy the envelope payment identity with utility `utilityAtLower` at `a`.
Then payment and the weighted tail are integrable, and expected payment equals expected
value-weighted allocation minus utility at `a` and minus the closed-tail integral. -/
theorem integral_payment_eq_integral_value_mul_q_sub_integral_tail_Ioi
    (D : ValueDistribution) {a : ℝ} {q p : ℝ → ℝ} (utilityAtLower : ℝ)
    (hsupport : ∀ᵐ value ∂(D : Measure ℝ), value ∈ Ici a)
    (hvalue : Integrable (fun value : ℝ ↦ value) (D : Measure ℝ))
    (hq_mono : MonotoneOn q (Ici a)) (hq_range : ∀ value ∈ Ici a, q value ∈ Icc 0 1)
    (hpayment : p =ᵐ[(D : Measure ℝ)] fun value ↦
      value * q value - utilityAtLower - ∫ cutoff in a..value, q cutoff) :
    Integrable p (D : Measure ℝ) ∧
      IntegrableOn (fun cutoff ↦ q cutoff * D.probAtLeast cutoff) (Ioi a) ∧
      (∫ value, p value ∂(D : Measure ℝ)) =
        (∫ value, value * q value ∂(D : Measure ℝ)) - utilityAtLower -
          ∫ cutoff in Ioi a, q cutoff * D.probAtLeast cutoff := by
  let qExt : ℝ → ℝ := fun value ↦ q (max a value)
  have hext (value : ℝ) (hv : a ≤ value) : qExt value = q value := by
    rw [show qExt value = q (max a value) from rfl, max_eq_right hv]
  have hmono : Monotone qExt := fun _ _ h ↦
    hq_mono (le_max_left _ _) (le_max_left _ _) (max_le_max_left a h)
  have hrange (value : ℝ) : qExt value ∈ Icc 0 1 :=
    hq_range _ (le_max_left _ _)
  have hweighted := integrable_value_mul_of_range D hmono.measurable hrange hvalue
  have hprimitive (value : ℝ) (hv : a ≤ value) :
      (∫ cutoff in a..value, qExt cutoff) = ∫ cutoff in a..value, q cutoff := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hv]
    exact fun cutoff hcutoff ↦ hext cutoff hcutoff.1
  have hcontinuous : Continuous (fun value ↦ ∫ cutoff in a..value, qExt cutoff) :=
    intervalIntegral.continuous_primitive (fun _ _ ↦ hmono.intervalIntegrable) a
  have hcumulative :
      Integrable (fun value ↦ ∫ cutoff in a..value, qExt cutoff) (D : Measure ℝ) := by
    apply (hvalue.sub (integrable_const a)).mono hcontinuous.measurable.aestronglyMeasurable
    filter_upwards with value
    change ‖∫ cutoff in a..value, qExt cutoff‖ ≤ ‖value - a‖
    rw [Real.norm_eq_abs (value - a), ← one_mul |value - a|]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun cutoff _ ↦ by
      simpa [Real.norm_eq_abs, abs_of_nonneg (hrange cutoff).1] using (hrange cutoff).2
  obtain ⟨htail_integrable, htail⟩ :=
    integral_cumulative_eq_integral_tail_Ioi D hsupport hmono (fun cutoff ↦ (hrange cutoff).1)
      hcumulative
  have hweighted_ae : (fun value ↦ value * qExt value) =ᵐ[(D : Measure ℝ)]
      fun value ↦ value * q value := by
    filter_upwards [hsupport] with value hv
    rw [hext value hv]
  have htail_ae : (fun cutoff ↦ qExt cutoff * D.probAtLeast cutoff) =ᵐ[volume.restrict (Ioi a)]
      fun cutoff ↦ q cutoff * D.probAtLeast cutoff := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with cutoff hcutoff
    rw [hext cutoff hcutoff.le]
  have hpayment_ext : p =ᵐ[(D : Measure ℝ)] fun value ↦
      value * qExt value - utilityAtLower - ∫ cutoff in a..value, qExt cutoff := by
    filter_upwards [hsupport, hpayment] with value hv hp
    simpa only [hext value hv, hprimitive value hv] using hp
  have hconstant : Integrable (fun _ : ℝ ↦ utilityAtLower) (D : Measure ℝ) := integrable_const _
  refine ⟨((hweighted.sub hconstant).sub hcumulative).congr hpayment_ext.symm,
    htail_integrable.congr htail_ae, ?_⟩
  have hsub := integral_sub (hweighted.sub hconstant) hcumulative
  simp only [Pi.sub_apply] at hsub
  rw [integral_congr_ae hpayment_ext, hsub, integral_sub hweighted hconstant,
    integral_congr_ae hweighted_ae, htail,
    integral_congr_ae htail_ae]
  simp

/-- **Density-free expected-payment identity.** Under envelope IC, expected
payment equals expected value-weighted allocation, minus lowest-type utility,
minus the allocation weighted by closed upper-tail probability.

No density or atomlessness assumption is required. -/
theorem expectedPayment_eq_integral_value_mul_q_sub_integral_tail
    {Action : Type u} (D : ValueDistribution)
    (P : SingleParameterProblem Action)
    [SingleParameterProblem.HasEnvelopeIC P]
    (horder : P.lowestType ≤ P.highestType)
    (hsupport : D.IsSupportedOnInterval P.lowestType P.highestType) :
    D.expectedPayment P =
      (∫ value, value * P.q value ∂(D : Measure ℝ)) -
        P.U P.lowestType -
        ∫ cutoff in P.lowestType..P.highestType,
          P.q cutoff * D.probAtLeast cutoff := by
  have hpayment_ae :
      (fun value => P.payment (P.strategy value)) =ᵐ[(D : Measure ℝ)]
        fun value =>
          value * clampedAllocation P horder value -
            P.U P.lowestType -
            ∫ cutoff in P.lowestType..value,
              clampedAllocation P horder cutoff := by
    filter_upwards [hsupport] with value hvalue
    rw [P.payment_identity value hvalue,
      clampedAllocation_eq_of_mem P horder hvalue,
      intervalIntegral_clampedAllocation_eq P horder hvalue]
  have hsupport_lower : ∀ᵐ value ∂(D : Measure ℝ), value ∈ Ici P.lowestType :=
    hsupport.mono fun _ hv ↦ hv.1
  obtain ⟨_, _, hpayment⟩ := D.integral_payment_eq_integral_value_mul_q_sub_integral_tail_Ioi
    (P.U P.lowestType) hsupport_lower (integrable_value_of_supportedOnInterval D hsupport)
    ((monotone_clampedAllocation P horder).monotoneOn (Ici P.lowestType))
    (fun value _ ↦ clampedAllocation_range P horder value) hpayment_ae
  have hvalue_ae : (fun value ↦ value * clampedAllocation P horder value) =ᵐ[(D : Measure ℝ)]
      fun value ↦ value * P.q value := by
    filter_upwards [hsupport] with value hvalue
    rw [clampedAllocation_eq_of_mem P horder hvalue]
  have htail : (∫ cutoff in Ioi P.lowestType,
      clampedAllocation P horder cutoff * D.probAtLeast cutoff) =
      ∫ cutoff in P.lowestType..P.highestType, P.q cutoff * D.probAtLeast cutoff := by
    rw [intervalIntegral.integral_of_le horder,
      setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
        Ioc_subset_Ioi_self]
    · apply setIntegral_congr_fun measurableSet_Ioc
      intro cutoff hcutoff
      change clampedAllocation P horder cutoff * D.probAtLeast cutoff =
        P.q cutoff * D.probAtLeast cutoff
      rw [clampedAllocation_eq_of_mem P horder ⟨hcutoff.1.le, hcutoff.2⟩]
    · refine Filter.Eventually.of_forall fun cutoff hcutoff ↦ ?_
      have habove : P.highestType < cutoff := lt_of_not_ge
        (fun hle ↦ hcutoff.2 ⟨hcutoff.1, hle⟩)
      have hzero : (D : Measure ℝ) (Ici cutoff) = 0 := by
        rw [measure_eq_zero_iff_ae_notMem]
        exact hsupport.mono fun value hv hge ↦ habove.not_ge (hge.trans hv.2)
      rw [probAtLeast, ← D.measureReal_eq_coe_coeFn, Measure.real_def, hzero]
      simp
  rw [expectedPayment, hpayment, integral_congr_ae hvalue_ae, htail]

/-! ## Density-based virtual surplus -/

/-- Absolute continuity removes the lower endpoint from an almost-sure closed
support interval. -/
private theorem ae_mem_Ioc_of_supported_of_absolutelyContinuous
    (D : ValueDistribution) {lower upper : ℝ}
    (hsupport : D.IsSupportedOnInterval lower upper)
    (hD : (D : Measure ℝ) ≪ volume) :
    ∀ᵐ value ∂(D : Measure ℝ), value ∈ Ioc lower upper := by
  have hlower : (D : Measure ℝ) {lower} = 0 :=
    hD (by simp)
  have hnotLower : ∀ᵐ value ∂(D : Measure ℝ), value ∉ ({lower} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.mp hlower
  filter_upwards [hsupport, hnotLower] with value hvalue hne
  have hne' : value ≠ lower := by
    simpa using hne
  exact ⟨lt_of_le_of_ne hvalue.1 hne'.symm, hvalue.2⟩

/-- Under absolute continuity and bounded support, expected value-weighted
allocation is an interval integral against the canonical real density. -/
private theorem integral_value_mul_q_eq_intervalIntegral_realDensity
    {Action : Type u} (D : ValueDistribution)
    (P : SingleParameterProblem Action)
    (horder : P.lowestType ≤ P.highestType)
    (hsupport : D.IsSupportedOnInterval P.lowestType P.highestType)
    (hD : (D : Measure ℝ) ≪ volume) :
    (∫ value, value * P.q value ∂(D : Measure ℝ)) =
      ∫ value in P.lowestType..P.highestType,
        P.q value * (value * D.realDensity value) := by
  have hIoc :=
    ae_mem_Ioc_of_supported_of_absolutelyContinuous D hsupport hD
  have hindicator :
      (∫ value, value * P.q value ∂(D : Measure ℝ)) =
        ∫ value,
          (Ioc P.lowestType P.highestType).indicator
            (fun value => value * P.q value) value ∂(D : Measure ℝ) := by
    apply integral_congr_ae
    filter_upwards [hIoc] with value hvalue
    rw [indicator_of_mem hvalue]
  have hdensity := D.integral_eq_integral_realDensity_mul
    ((Ioc P.lowestType P.highestType).indicator
      (fun value => value * P.q value)) hD
  have hvolume :
      (∫ value,
          D.realDensity value *
            (Ioc P.lowestType P.highestType).indicator
              (fun value => value * P.q value) value ∂volume) =
        ∫ value in Ioc P.lowestType P.highestType,
          D.realDensity value * (value * P.q value) ∂volume := by
    rw [← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards with value
    by_cases hvalue : value ∈ Ioc P.lowestType P.highestType <;>
      simp [hvalue]
  rw [hindicator, hdensity, hvolume,
    ← intervalIntegral.integral_of_le horder]
  apply intervalIntegral.integral_congr
  intro value _
  ring

/-- The canonical density contribution to virtual surplus is interval
integrable under envelope IC and bounded support. -/
private theorem intervalIntegrable_q_mul_value_mul_realDensity
    {Action : Type u} (D : ValueDistribution)
    (P : SingleParameterProblem Action)
    [SingleParameterProblem.HasEnvelopeIC P]
    (horder : P.lowestType ≤ P.highestType)
    (hsupport : D.IsSupportedOnInterval P.lowestType P.highestType)
    (hD : (D : Measure ℝ) ≪ volume) :
    IntervalIntegrable
      (fun value => P.q value * (value * D.realDensity value))
      volume P.lowestType P.highestType := by
  have hglobal :
      Integrable
        (fun value =>
          D.realDensity value *
            (value * clampedAllocation P horder value)) volume := by
    simpa [realDensity] using
      (integrable_rnDeriv_smul_iff hD).mpr
        (integrable_value_mul_of_range D (measurable_clampedAllocation P horder)
          (clampedAllocation_range P horder) (integrable_value_of_supportedOnInterval D hsupport))
  apply IntervalIntegrable.congr _ hglobal.intervalIntegrable
  intro value hvalue
  rw [uIoc_of_le horder] at hvalue
  have hvalueClosed : value ∈ P.typeInterval :=
    ⟨hvalue.1.le, hvalue.2⟩
  change D.realDensity value *
      (value * clampedAllocation P horder value) =
    P.q value * (value * D.realDensity value)
  rw [clampedAllocation_eq_of_mem P horder hvalueClosed]
  ring

/-- Allocation times closed-tail demand is interval integrable under envelope
IC. -/
private theorem intervalIntegrable_q_mul_probAtLeast
    {Action : Type u} (D : ValueDistribution)
    (P : SingleParameterProblem Action)
    [SingleParameterProblem.HasEnvelopeIC P]
    (horder : P.lowestType ≤ P.highestType) :
    IntervalIntegrable
      (fun value => P.q value * D.probAtLeast value)
      volume P.lowestType P.highestType := by
  have hclampedIntegrableOn :
      IntegrableOn
        (fun value =>
          clampedAllocation P horder value * D.probAtLeast value)
        (Ioc P.lowestType P.highestType) volume := by
    apply Integrable.of_bound
      ((measurable_clampedAllocation P horder).mul
        D.antitone_probAtLeast.measurable).aestronglyMeasurable.restrict
      1
    filter_upwards with value
    have hq := clampedAllocation_range P horder value
    have hprobNonneg := D.probAtLeast_nonneg value
    have hprobOne := D.probAtLeast_le_one value
    rw [Real.norm_eq_abs, Pi.mul_apply,
      abs_of_nonneg (mul_nonneg hq.1 hprobNonneg)]
    exact ((mul_le_of_le_one_left hprobNonneg hq.2).trans hprobOne)
  have hclampedIntervalIntegrable :
      IntervalIntegrable
        (fun value =>
          clampedAllocation P horder value * D.probAtLeast value)
        volume P.lowestType P.highestType :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le horder).mpr
      hclampedIntegrableOn
  apply IntervalIntegrable.congr _ hclampedIntervalIntegrable
  intro value hvalue
  rw [uIoc_of_le horder] at hvalue
  change clampedAllocation P horder value * D.probAtLeast value =
    P.q value * D.probAtLeast value
  rw [clampedAllocation_eq_of_mem P horder
    ⟨hvalue.1.le, hvalue.2⟩]

/-- Under envelope IC and absolute continuity, allocation times the canonical
real density is interval integrable. -/
theorem intervalIntegrable_q_mul_realDensity
    {Action : Type u} (D : ValueDistribution)
    (P : SingleParameterProblem Action)
    [SingleParameterProblem.HasEnvelopeIC P]
    (horder : P.lowestType ≤ P.highestType)
    (hD : (D : Measure ℝ) ≪ volume) :
    IntervalIntegrable
      (fun value => P.q value * D.realDensity value)
      volume P.lowestType P.highestType := by
  have hglobal :
      Integrable
        (fun value =>
          D.realDensity value * clampedAllocation P horder value)
        volume := by
    simpa [realDensity] using
      (integrable_rnDeriv_smul_iff hD).mpr
        (integrable_clampedAllocation D P horder)
  apply IntervalIntegrable.congr _ hglobal.intervalIntegrable
  intro value hvalue
  rw [uIoc_of_le horder] at hvalue
  change D.realDensity value * clampedAllocation P horder value =
    P.q value * D.realDensity value
  rw [clampedAllocation_eq_of_mem P horder
    ⟨hvalue.1.le, hvalue.2⟩]
  ring

/-- Under envelope IC, absolute continuity, and bounded support, allocation
times the canonical virtual-surplus weight is interval integrable. -/
theorem intervalIntegrable_q_mul_virtualSurplusWeight_realDensity
    {Action : Type u} (D : ValueDistribution)
    (P : SingleParameterProblem Action)
    [SingleParameterProblem.HasEnvelopeIC P]
    (horder : P.lowestType ≤ P.highestType)
    (hsupport : D.IsSupportedOnInterval P.lowestType P.highestType)
    (hD : (D : Measure ℝ) ≪ volume) :
    IntervalIntegrable
      (fun value =>
        P.q value * D.virtualSurplusWeight D.realDensity value)
      volume P.lowestType P.highestType := by
  have hdensity :=
    intervalIntegrable_q_mul_value_mul_realDensity
      D P horder hsupport hD
  have htail := intervalIntegrable_q_mul_probAtLeast D P horder
  apply IntervalIntegrable.congr _ (hdensity.sub htail)
  intro value _
  simp only [virtualSurplusWeight]
  ring

/-- **Canonical virtual-surplus expected-payment identity.** For an
absolutely continuous value distribution, expected payment is induced
allocation integrated against the canonical virtual-surplus weight, minus
lowest-type utility. -/
theorem expectedPayment_eq_integral_q_mul_virtualSurplusWeight_realDensity
    {Action : Type u} (D : ValueDistribution)
    (P : SingleParameterProblem Action)
    [SingleParameterProblem.HasEnvelopeIC P]
    (horder : P.lowestType ≤ P.highestType)
    (hsupport : D.IsSupportedOnInterval P.lowestType P.highestType)
    (hD : (D : Measure ℝ) ≪ volume) :
    D.expectedPayment P =
      (∫ value in P.lowestType..P.highestType,
        P.q value *
          D.virtualSurplusWeight D.realDensity value) -
        P.U P.lowestType := by
  have hdensity :=
    intervalIntegrable_q_mul_value_mul_realDensity
      D P horder hsupport hD
  have htail := intervalIntegrable_q_mul_probAtLeast D P horder
  rw [D.expectedPayment_eq_integral_value_mul_q_sub_integral_tail
      P horder hsupport,
    integral_value_mul_q_eq_intervalIntegral_realDensity
      D P horder hsupport hD]
  have hcombine :
      (∫ value in P.lowestType..P.highestType,
          P.q value * (value * D.realDensity value)) -
        ∫ value in P.lowestType..P.highestType,
          P.q value * D.probAtLeast value =
        ∫ value in P.lowestType..P.highestType,
          P.q value *
            D.virtualSurplusWeight D.realDensity value := by
    rw [← intervalIntegral.integral_sub hdensity htail]
    apply intervalIntegral.integral_congr
    intro value _
    simp only [virtualSurplusWeight]
    ring
  calc
    (∫ value in P.lowestType..P.highestType,
        P.q value * (value * D.realDensity value)) -
          P.U P.lowestType -
        ∫ value in P.lowestType..P.highestType,
          P.q value * D.probAtLeast value =
      ((∫ value in P.lowestType..P.highestType,
          P.q value * (value * D.realDensity value)) -
        ∫ value in P.lowestType..P.highestType,
          P.q value * D.probAtLeast value) -
        P.U P.lowestType := by ring
    _ = (∫ value in P.lowestType..P.highestType,
          P.q value *
            D.virtualSurplusWeight D.realDensity value) -
        P.U P.lowestType := by rw [hcombine]

/-- **Chosen-density virtual-surplus expected-payment identity.** Any density
that agrees almost everywhere with the canonical real density on the type
interval gives the same virtual-surplus formula. -/
theorem expectedPayment_eq_integral_q_mul_virtualSurplusWeight
    {Action : Type u} (D : ValueDistribution)
    (P : SingleParameterProblem Action)
    [SingleParameterProblem.HasEnvelopeIC P]
    (density : ℝ → ℝ)
    (horder : P.lowestType ≤ P.highestType)
    (hsupport : D.IsSupportedOnInterval P.lowestType P.highestType)
    (hD : (D : Measure ℝ) ≪ volume)
    (hdensity :
      density =ᵐ[volume.restrict P.typeInterval] D.realDensity) :
    D.expectedPayment P =
      (∫ value in P.lowestType..P.highestType,
        P.q value * D.virtualSurplusWeight density value) -
        P.U P.lowestType := by
  rw [D.expectedPayment_eq_integral_q_mul_virtualSurplusWeight_realDensity
    P horder hsupport hD]
  have hdensityOnIntegral :
      density =ᵐ[volume.restrict
        (uIoc P.lowestType P.highestType)] D.realDensity := by
    apply ae_restrict_of_ae_restrict_of_subset uIoc_subset_uIcc
    simp only [uIcc_of_le horder]
    exact hdensity
  congr 1
  apply intervalIntegral.integral_congr_ae_restrict
  filter_upwards [hdensityOnIntegral] with value hdensityValue
  simp [virtualSurplusWeight, hdensityValue]

/-- **Atomless CDF expected-payment identity.** For an absolutely continuous
value distribution, closed-tail demand equals one minus the CDF, so the
chosen-density virtual-surplus formula has its familiar CDF form. -/
theorem expectedPayment_eq_integral_q_mul_sub_one_sub_cdf
    {Action : Type u} (D : ValueDistribution)
    (P : SingleParameterProblem Action)
    [SingleParameterProblem.HasEnvelopeIC P]
    (density : ℝ → ℝ)
    (horder : P.lowestType ≤ P.highestType)
    (hsupport : D.IsSupportedOnInterval P.lowestType P.highestType)
    (hD : (D : Measure ℝ) ≪ volume)
    (hdensity :
      density =ᵐ[volume.restrict P.typeInterval] D.realDensity) :
    D.expectedPayment P =
      (∫ value in P.lowestType..P.highestType,
        P.q value *
          (value * density value -
            (1 - cdf (D : Measure ℝ) value))) -
        P.U P.lowestType := by
  rw [D.expectedPayment_eq_integral_q_mul_virtualSurplusWeight
    P density horder hsupport hD hdensity]
  let : NullSingletonClass (D : Measure ℝ) :=
    ⟨fun _ => hD (by simp)⟩
  congr 1
  apply intervalIntegral.integral_congr
  intro value _
  change P.q value * D.virtualSurplusWeight density value =
    P.q value *
      (value * density value - (1 - cdf (D : Measure ℝ) value))
  rw [D.virtualSurplusWeight_eq_sub_one_sub_cdf density value]

end ValueDistribution

end

end MathEconLib
