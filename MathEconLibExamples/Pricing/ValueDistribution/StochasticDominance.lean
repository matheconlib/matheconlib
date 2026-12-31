/-
Copyright (c) 2026 Jingyuan Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingyuan Li
-/
module

public import MathEconLib.ForMathlib.MeasureTheory.LikelihoodRatio
public import MathEconLib.Pricing.ValueDistribution.StochasticDominance

/-!
# Demand under first-order stochastic dominance: a point mass and a fair coin

A checked application of `ValueDistribution.probAtLeast_le_of_stochasticLE`. Buyers in the first
market all value the good at `0`. In the second market, half value it at `0` and half at `1`.
The first distribution is stochastically below the second, so demand is weakly higher in the
second market at every price.

At the posted price `1`, demand rises from `0` to `1 / 2`. Both strict upper tails at `1` have
mass zero, so a comparison of open tails would only give `0 ≤ 0`. The positive demand in the
second market comes from buyers whose value equals the price, which `probAtLeast` counts because it
uses the closed tail `[1, ∞)`.

The same two laws also check the expected-utility comparison `StochasticLE.integral_le` with the
signed utility `u x = 2 * x - 1`: expected utility rises from `-1` to `0`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace MathEconLib.ValueDistribution.StochasticDominanceExamples

/-- Every buyer values the good at `0`. -/
noncomputable def zeroValue : ValueDistribution :=
  ⟨Measure.dirac 0, inferInstance⟩

/-- Half the buyers value the good at `0` and half value it at `1`. -/
noncomputable def coinValue : ValueDistribution :=
  ⟨(2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1,
    ⟨by simp [ENNReal.inv_two_add_inv_two]⟩⟩

/-- Demand is the real-valued probability of the closed upper tail. -/
theorem probAtLeast_eq_measureReal (D : ValueDistribution) (price : ℝ) :
    D.probAtLeast price = (D : Measure ℝ).real (Ici price) := by
  rw [probAtLeast, ← D.measureReal_eq_coe_coeFn]

/-- The point mass at `0` is stochastically below the fair coin on `{0, 1}`. -/
theorem zeroValue_stochasticLE_coinValue :
    StochasticLE (zeroValue : Measure ℝ) (coinValue : Measure ℝ) := by
  have h := ((StochasticLE.refl (Measure.dirac (0 : ℝ))).smul 2⁻¹).add
    ((StochasticLE.dirac_of_le (zero_le_one' ℝ)).smul 2⁻¹)
  rwa [← add_smul, ENNReal.inv_two_add_inv_two, one_smul] at h

/-- **Checked application.** Demand in the coin market is weakly higher at every price. -/
theorem zeroValue_probAtLeast_le_coinValue (price : ℝ) :
    zeroValue.probAtLeast price ≤ coinValue.probAtLeast price :=
  probAtLeast_le_of_stochasticLE zeroValue_stochasticLE_coinValue price

/-- No buyer in the first market purchases at price `1`. -/
theorem zeroValue_probAtLeast_one : zeroValue.probAtLeast 1 = 0 := by
  rw [probAtLeast_eq_measureReal]
  change (Measure.dirac (0 : ℝ)).real (Ici 1) = 0
  rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Ici]
  norm_num [Set.indicator]

/-- Half of the buyers in the coin market purchase at price `1`. -/
theorem coinValue_probAtLeast_one : coinValue.probAtLeast 1 = 1 / 2 := by
  rw [probAtLeast_eq_measureReal]
  change ((2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1).real (Ici 1) =
    1 / 2
  rw [measureReal_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ measurableSet_Ici, Measure.dirac_apply' _ measurableSet_Ici]
  norm_num [Set.indicator]

/-- Neither market has any buyer with value strictly above `1`. -/
theorem measure_Ioi_one_eq_zero :
    (zeroValue : Measure ℝ) (Ioi 1) = 0 ∧ (coinValue : Measure ℝ) (Ioi 1) = 0 := by
  constructor
  · change Measure.dirac (0 : ℝ) (Ioi 1) = 0
    rw [Measure.dirac_apply' _ measurableSet_Ioi]
    norm_num [Set.indicator]
  · change ((2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 : Measure ℝ)
      (Ioi 1) = 0
    rw [add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ measurableSet_Ioi, Measure.dirac_apply' _ measurableSet_Ioi]
    norm_num [Set.indicator]

/-- At price `1`, the comparison is strict: demand rises from `0` to `1 / 2`, and all of the
increase comes from buyers whose value equals the price. -/
theorem zeroValue_probAtLeast_one_lt_coinValue :
    zeroValue.probAtLeast 1 < coinValue.probAtLeast 1 := by
  rw [zeroValue_probAtLeast_one, coinValue_probAtLeast_one]
  norm_num

/-! ### A signed utility

The utility `u x = 2 * x - 1` is negative at `0` and positive at `1`, so its expectation under the
coin uses both the positive and the negative part in the proof of `StochasticLE.integral_le`. -/

/-- The signed utility `u x = 2 * x - 1`. -/
def signedUtility (x : ℝ) : ℝ := 2 * x - 1

theorem monotone_signedUtility : Monotone signedUtility := fun a b hab => by
  unfold signedUtility
  linarith

theorem measurable_signedUtility : Measurable signedUtility := by
  unfold signedUtility
  fun_prop

theorem integrable_signedUtility_zeroValue :
    Integrable signedUtility (zeroValue : Measure ℝ) :=
  integrable_dirac (by simp)

theorem integrable_signedUtility_coinValue :
    Integrable signedUtility (coinValue : Measure ℝ) :=
  ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
    ((integrable_dirac (by simp)).smul_measure (by simp))

/-- **Checked application.** Expected signed utility is weakly higher in the coin market. -/
theorem integral_signedUtility_zeroValue_le_coinValue :
    ∫ x, signedUtility x ∂(zeroValue : Measure ℝ) ≤
      ∫ x, signedUtility x ∂(coinValue : Measure ℝ) :=
  zeroValue_stochasticLE_coinValue.integral_le measurable_signedUtility monotone_signedUtility
    integrable_signedUtility_zeroValue integrable_signedUtility_coinValue

/-- Under the point mass at `0`, expected signed utility is `-1`. -/
theorem integral_signedUtility_zeroValue :
    ∫ x, signedUtility x ∂(zeroValue : Measure ℝ) = -1 := by
  change ∫ x, signedUtility x ∂(Measure.dirac (0 : ℝ)) = -1
  rw [integral_dirac]
  norm_num [signedUtility]

/-- Under the fair coin, expected signed utility is `0`: the loss `-1` at `0` and the gain `1` at
`1` cancel. -/
theorem integral_signedUtility_coinValue :
    ∫ x, signedUtility x ∂(coinValue : Measure ℝ) = 0 := by
  change ∫ x, signedUtility x ∂((2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ) +
    (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 : Measure ℝ) = 0
  rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
      ((integrable_dirac (by simp)).smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num [signedUtility]

/-! ### The same comparison from likelihood-ratio order

Against the reference measure `δ₀ + δ₁`, the point mass at `0` has density `(1, 0)` at `(0, 1)` and
the fair coin has density `(1/2, 1/2)`. Both densities vanish elsewhere. These representatives
satisfy the cross-product criterion, so `LikelihoodRatioLEOn.stochasticLE_withDensity` recovers
`zeroValue_stochasticLE_coinValue`, and the demand and utility checks above follow from it. -/

/-- The reference measure `δ₀ + δ₁`. -/
noncomputable def reference : Measure ℝ := Measure.dirac 0 + Measure.dirac 1

/-- The density of the point mass at `0` with respect to `reference`. -/
noncomputable def zeroDensity (x : ℝ) : ℝ := if x = 0 then 1 else 0

/-- The density of the fair coin with respect to `reference`. -/
noncomputable def coinDensity (x : ℝ) : ℝ := if x = 0 ∨ x = 1 then 1 / 2 else 0

/-- The chosen densities satisfy the likelihood-ratio criterion. -/
theorem zeroDensity_likelihoodRatio_coinDensity : LikelihoodRatioLEOn zeroDensity coinDensity := by
  intro x y hxy
  by_cases hy : y = 0
  · subst hy
    by_cases hx : x = 0
    · subst hx
      simp [zeroDensity, coinDensity]
    · have hx1 : x ≠ 1 := by linarith [lt_of_le_of_ne hxy hx]
      simp [zeroDensity, coinDensity, hx, hx1]
  · have hc : 0 ≤ coinDensity y := by unfold coinDensity; split_ifs <;> norm_num
    have hz : 0 ≤ zeroDensity x := by unfold zeroDensity; split_ifs <;> norm_num
    simpa [zeroDensity, hy] using mul_nonneg hc hz

/-- Every real function is integrable against `reference`, which is a finite sum of point
masses. -/
theorem integrable_reference (f : ℝ → ℝ) : Integrable f reference :=
  (integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))

/-- Integrals against `reference` add the values at `0` and `1`. -/
theorem integral_reference (f : ℝ → ℝ) : ∫ x, f x ∂reference = f 0 + f 1 := by
  rw [reference, integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, integral_dirac]

/-- The density `zeroDensity` gives the point mass at `0`. -/
theorem reference_withDensity_zeroDensity :
    reference.withDensity (fun x => ENNReal.ofReal (zeroDensity x)) = (zeroValue : Measure ℝ) := by
  change _ = Measure.dirac (0 : ℝ)
  rw [reference, withDensity_add_measure, dirac_withDensity, dirac_withDensity]
  simp [zeroDensity]

/-- The density `coinDensity` gives the fair coin. -/
theorem reference_withDensity_coinDensity :
    reference.withDensity (fun x => ENNReal.ofReal (coinDensity x)) = (coinValue : Measure ℝ) := by
  change _ = (2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1
  rw [reference, withDensity_add_measure, dirac_withDensity, dirac_withDensity]
  simp [coinDensity]

/-- **Checked application of the density bridge.** Likelihood-ratio order of the two densities
gives the first-order comparison of the value distributions. -/
theorem zeroValue_stochasticLE_coinValue_of_likelihoodRatio :
    StochasticLE (zeroValue : Measure ℝ) (coinValue : Measure ℝ) := by
  have h := zeroDensity_likelihoodRatio_coinDensity.stochasticLE_withDensity
    (μ := reference)
    (Filter.Eventually.of_forall fun x => by unfold zeroDensity; split_ifs <;> norm_num)
    (Filter.Eventually.of_forall fun x => by unfold coinDensity; split_ifs <;> norm_num)
    (integrable_reference _) (integrable_reference _)
    (by rw [integral_reference]; norm_num [zeroDensity])
    (by rw [integral_reference]; norm_num [coinDensity])
  rwa [reference_withDensity_zeroDensity, reference_withDensity_coinDensity] at h

/-- Demand at price `1` rises from `0` to `1 / 2` under the comparison derived from the densities.
Both strict tails at `1` are zero (`measure_Ioi_one_eq_zero`), so the increase comes from buyers
whose value equals the price. -/
theorem probAtLeast_one_of_likelihoodRatio :
    zeroValue.probAtLeast 1 ≤ coinValue.probAtLeast 1 ∧
      zeroValue.probAtLeast 1 = 0 ∧ coinValue.probAtLeast 1 = 1 / 2 :=
  ⟨probAtLeast_le_of_stochasticLE zeroValue_stochasticLE_coinValue_of_likelihoodRatio 1,
    zeroValue_probAtLeast_one, coinValue_probAtLeast_one⟩

/-- Expected signed utility rises from `-1` to `0` under the comparison derived from the
densities. -/
theorem integral_signedUtility_le_of_likelihoodRatio :
    ∫ x, signedUtility x ∂(zeroValue : Measure ℝ) ≤
      ∫ x, signedUtility x ∂(coinValue : Measure ℝ) :=
  zeroValue_stochasticLE_coinValue_of_likelihoodRatio.integral_le measurable_signedUtility
    monotone_signedUtility integrable_signedUtility_zeroValue integrable_signedUtility_coinValue

/-! ### Boundary check -/

/-- The direction matters: the point mass at `1` is not stochastically below the point mass at
`0`, even though the open tail `Ioi 1` has mass zero under both. -/
theorem not_dirac_one_stochasticLE_dirac_zero :
    ¬ StochasticLE (Measure.dirac (1 : ℝ)) (Measure.dirac 0) := by
  rw [stochasticLE_dirac_iff]
  norm_num

end MathEconLib.ValueDistribution.StochasticDominanceExamples
