/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.ValueDistribution.ExpectedPayment
public import Mathlib.Probability.Distributions.Exponential

/-!
# Expected payment for a graded allocation under exponential values

A rate-one exponential prior has types in `[0, ∞)`. The allocation probability at type `v`
is `1 - exp (-v)`. With zero utility at type zero, the payment is `1 - (1 + v) * exp (-v)`.
The half-line expected-payment identity gives expected payment `1/4`.
-/

@[expose] public section

noncomputable section

namespace MathEconLibExamples.ValueDistribution.ExponentialPayment

open MathEconLib MeasureTheory ProbabilityTheory Real Set

/-- The rate-one exponential valuation law. -/
def prior : ValueDistribution :=
  ⟨expMeasure 1, isProbabilityMeasure_expMeasure zero_lt_one⟩

/-- Allocation probability at a nonnegative type. -/
def allocation (value : ℝ) : ℝ := 1 - exp (-value)

/-- The payment for the graded allocation with zero utility at type zero. -/
def payment (value : ℝ) : ℝ := 1 - (1 + value) * exp (-value)

private theorem coe_prior :
    (prior : Measure ℝ) =
      (volume.restrict (Ici (0 : ℝ))).withDensity (fun value ↦ ENNReal.ofReal (exp (-value))) := by
  change volume.withDensity (exponentialPDF 1) = _
  rw [← withDensity_indicator measurableSet_Ici]
  congr 1
  funext value
  by_cases hvalue : 0 ≤ value <;> simp [exponentialPDF_eq, hvalue]

private theorem prior_support : ∀ᵐ value ∂(prior : Measure ℝ), value ∈ Ici 0 := by
  rw [coe_prior]
  exact (withDensity_absolutelyContinuous _ _).ae_le (self_mem_ae_restrict measurableSet_Ici)

private theorem integral_value_mul_exp (rate : ℝ) (hrate : 0 < rate) :
    (∫ value in Ioi (0 : ℝ), value * exp (-(rate * value))) = (1 / rate) ^ 2 := by
  have hgamma : Gamma (2 : ℝ) = 1 := by norm_num [Gamma_ofNat_eq_factorial 1]
  simpa only [show (2 : ℝ) - 1 = 1 by norm_num, rpow_one, rpow_two, hgamma, mul_one] using
    integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) hrate

private theorem integrableOn_value_mul_exp (rate : ℝ) (hrate : 0 < rate) :
    IntegrableOn (fun value ↦ value * exp (-(rate * value))) (Ioi 0) := by
  have hunit : IntegrableOn (fun value : ℝ ↦ exp (-value) * value) (Ioi 0) := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num, rpow_one] using
      GammaIntegral_convergent (s := 2) zero_lt_two
  have hscaled := (integrableOn_Ioi_comp_mul_left_iff _ 0 hrate).mpr
    (by simpa only [mul_zero] using hunit)
  refine IntegrableOn.congr_fun (hscaled.const_mul rate⁻¹) (fun value _ ↦ ?_) measurableSet_Ioi
  calc
    rate⁻¹ * (exp (-(rate * value)) * (rate * value)) =
        (rate⁻¹ * rate) * (value * exp (-(rate * value))) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hrate.ne', one_mul]

private theorem prior_firstMoment : Integrable (fun value : ℝ ↦ value) (prior : Measure ℝ) := by
  rw [coe_prior, integrable_withDensity_iff (by fun_prop) (by simp)]
  simp only [ENNReal.toReal_ofReal (exp_nonneg _)]
  change IntegrableOn (fun value ↦ value * exp (-value)) (Ici 0)
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  simpa only [one_mul] using integrableOn_value_mul_exp 1 zero_lt_one

private theorem allocation_monotone : MonotoneOn allocation (Ici 0) := by
  intro lower _ upper _ horder
  exact sub_le_sub_left (exp_le_exp.mpr (neg_le_neg horder)) 1

private theorem allocation_range (value : ℝ) (hvalue : value ∈ Ici 0) :
    allocation value ∈ Icc 0 1 := by
  exact ⟨sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hvalue)),
    sub_le_self _ (exp_nonneg _)⟩

private theorem payment_eq_envelope :
    payment =ᵐ[(prior : Measure ℝ)] fun value ↦
      value * allocation value - (0 : ℝ) - ∫ cutoff in (0 : ℝ)..value, allocation cutoff := by
  refine Filter.Eventually.of_forall fun value ↦ ?_
  change payment value =
    value * allocation value - 0 - ∫ cutoff in (0 : ℝ)..value, allocation cutoff
  have hprimitive :
      (∫ cutoff in (0 : ℝ)..value, allocation cutoff) = value - (1 - exp (-value)) := by
    have hexp : IntervalIntegrable (fun cutoff : ℝ ↦ exp (-cutoff)) volume 0 value :=
      (continuous_exp.comp continuous_neg).intervalIntegrable 0 value
    unfold allocation
    rw [intervalIntegral.integral_sub intervalIntegrable_const hexp,
      intervalIntegral.integral_const, intervalIntegral.integral_comp_neg, integral_exp]
    simp
  rw [hprimitive, payment, allocation]
  ring

private theorem probAtLeast_prior {cutoff : ℝ} (hcutoff : 0 ≤ cutoff) :
    prior.probAtLeast cutoff = exp (-cutoff) := by
  have : NullSingletonClass (prior : Measure ℝ) := by
    rw [coe_prior]
    infer_instance
  rw [prior.probAtLeast_eq_one_sub_cdf]
  change 1 - cdf (expMeasure 1) cutoff = _
  simp [cdf_expMeasure_eq zero_lt_one cutoff, hcutoff]

private theorem integral_value_mul_allocation :
    (∫ value, value * allocation value ∂(prior : Measure ℝ)) = 3 / 4 := by
  rw [coe_prior, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  simp only [ENNReal.toReal_ofReal (exp_nonneg _), smul_eq_mul]
  rw [integral_Ici_eq_integral_Ioi]
  have hdecompose (value : ℝ) :
      exp (-value) * (value * allocation value) =
        value * exp (-(1 * value)) - value * exp (-(2 * value)) := by
    rw [allocation, one_mul, show -(2 * value) = -value + -value by ring, exp_add]
    ring
  simp_rw [hdecompose]
  rw [integral_sub (integrableOn_value_mul_exp 1 zero_lt_one)
      (integrableOn_value_mul_exp 2 zero_lt_two),
    integral_value_mul_exp 1 zero_lt_one, integral_value_mul_exp 2 zero_lt_two]
  norm_num

private theorem integral_allocation_mul_tail :
    (∫ cutoff in Ioi (0 : ℝ), allocation cutoff * prior.probAtLeast cutoff) = 1 / 2 := by
  calc
    _ = ∫ cutoff in Ioi (0 : ℝ), exp (-cutoff) - exp (-2 * cutoff) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro cutoff hcutoff
      dsimp only
      rw [probAtLeast_prior hcutoff.le, allocation,
        show -2 * cutoff = -cutoff + -cutoff by ring, exp_add]
      ring
    _ = 1 / 2 := by
      rw [integral_sub (integrableOn_exp_neg_Ioi 0)
          (integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0),
        integral_exp_neg_Ioi_zero, integral_exp_mul_Ioi (a := -2) (by norm_num)]
      norm_num

/-- The mean payment under a rate-one exponential valuation is `1/4`. -/
theorem expectedPayment_eq_oneQuarter :
    (∫ value, payment value ∂(prior : Measure ℝ)) = 1 / 4 := by
  rw [(prior.integral_payment_eq_integral_value_mul_q_sub_integral_tail_Ioi 0
      prior_support prior_firstMoment allocation_monotone allocation_range payment_eq_envelope).2.2,
    integral_value_mul_allocation, integral_allocation_mul_tail]
  norm_num

end MathEconLibExamples.ValueDistribution.ExponentialPayment
