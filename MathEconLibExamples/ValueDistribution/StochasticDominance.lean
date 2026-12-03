/-
Copyright (c) 2026 Jingyuan Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingyuan Li
-/
module

public import MathEconLib.ValueDistribution.StochasticDominance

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
  rw [measureReal_def, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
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
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      Measure.dirac_apply' _ measurableSet_Ioi, Measure.dirac_apply' _ measurableSet_Ioi]
    norm_num [Set.indicator]

/-- At price `1`, the comparison is strict: demand rises from `0` to `1 / 2`, and all of the
increase comes from buyers whose value equals the price. -/
theorem zeroValue_probAtLeast_one_lt_coinValue :
    zeroValue.probAtLeast 1 < coinValue.probAtLeast 1 := by
  rw [zeroValue_probAtLeast_one, coinValue_probAtLeast_one]
  norm_num

end MathEconLib.ValueDistribution.StochasticDominanceExamples
