/-
Copyright (c) 2027 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

public import MathEconLib.Econometrics.Adjustment.AugmentedMean
public import MathEconLib.Econometrics.Adjustment.Propensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Doubly robust adjustment: inverse propensity weighting, and two failures

The adjustment theorem takes the source and target populations as two measures. For the mean of a
potential outcome, the target is the whole population, the source is the treated group, and the
weight is one over the propensity score. For the effect on the treated, the source is the untreated
group, and `MathEconLib.Adjustment.rnDeriv_map_restrict_compl` gives the odds of treatment.

Two failures show what the hypotheses exclude.

* A weight with the wrong scale is biased when the regression is also wrong.
* A regression that is correct wherever the source has observations can still be wrong in a stratum
  that only the target has. The error there is the same for every weight. That the regression is
  correct in such a stratum is an assumption about extrapolation, separate from its being correct on
  the source.

## Main statements

* `integral_inverse_propensity`: inverse propensity weighting, for the whole population.
* `bias_of_unnormalized_weight`, `bias_without_overlap`: the two failures.
* `no_bias_of_cancellation`, `bias_eq_sensitivity_bound`: wrong regressions in strata that do not
  balance can cancel, or attain the sensitivity bound.

## References

* J. M. Robins, A. Rotnitzky, and L. P. Zhao (1994), "Estimation of Regression Coefficients When
  Some Regressors Are Not Always Observed", *Journal of the American Statistical Association*
  **89**(427), 846–866.
  [DOI: 10.1080/01621459.1994.10476818](https://doi.org/10.1080/01621459.1994.10476818)
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace MathEconLib.Examples.Econometrics.DoublyRobust

open MathEconLib.Adjustment

section Weights

variable {𝒵 𝒳 : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳] {μ : Measure 𝒵} [IsFiniteMeasure μ]
  {X : 𝒵 → 𝒳} {D : Set 𝒵} {Y : 𝒵 → ℝ} {e m : 𝒳 → ℝ}

/-- **Inverse propensity weighting.** Outcomes are observed in the group `D`, and `m` is their
regression there. If the propensity score is positive, weighting by its inverse gives the mean of
`m` in the whole population. This is the adjusted mean with the candidate regression zero. -/
theorem integral_inverse_propensity (hX : Measurable X) (hD : MeasurableSet D) (he : Measurable e)
    (propensity : μ[D.indicator 1 | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
      fun z ↦ e (X z)) (overlap : ∀ᵐ z ∂μ, 0 < e (X z))
    (hY : IntegrableOn Y D μ)
    (regression : (μ.restrict D)[Y | MeasurableSpace.comap X inferInstance] =ᵐ[μ.restrict D]
      fun z ↦ m (X z))
    (hm : Integrable m (μ.map X))
    (hwY : IntegrableOn (fun z ↦ 1 / e (X z) * (Y z - m (X z))) D μ) :
    ∫ z in D, 1 / e (X z) * Y z ∂μ = ∫ z, m (X z) ∂μ := by
  have key := augmentedMean_eq (r := 0) (w := fun x ↦ 1 / e x) hX.aemeasurable
    (map_absolutelyContinuous_map_restrict hX hD he propensity overlap)
    (rnDeriv_map_map_restrict hX hD he propensity overlap)
    (integral_smul_sub_eq_zero hX hY regression
      (measurable_const.div he).aestronglyMeasurable hwY) hwY hm (integrable_zero _ _ _)
    (.of_forall fun _ ↦ .inl rfl)
  rw [integral_map hX.aemeasurable hm.aestronglyMeasurable] at key
  simpa [augmentedMean] using key

end Weights

section Counterexamples

/-- The target is one of two strata, and the source has half of its mass in each. The density ratio
is two on the target stratum and zero on the other. Half of it, with a regression that is off by one
on the target stratum, gives the bias `-1/2`. -/
theorem bias_of_unnormalized_weight :
    augmentedMean (Measure.dirac true)
        ((2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false) id
        (fun x ↦ if x then (1 : ℝ) else 0) 0 (fun x ↦ if x then 1 else 0) -
      ∫ x, (if x then (1 : ℝ) else 0) ∂Measure.dirac true = -(1 / 2) := by
  have h (b : Bool) : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac b) :=
    Measure.smul_finite _ (by simp)
  rw [augmentedMean, integral_add_measure (.of_finite) (.of_finite)]
  simp [integral_smul_measure]
  norm_num

/-- The target has two strata, and the source has only the stratum `false`. The regression is
correct on the source (`support`). The error is then the error of the extrapolation to the stratum
`true`, for every weight. The source outcomes do not depend on `m true`, so they cannot show whether
the extrapolation is correct. -/
theorem bias_without_overlap (m r w : Bool → ℝ) (support : r false = m false) :
    augmentedMean (.dirac false + .dirac true) (.dirac false) id m r w -
      ∫ x, m x ∂(.dirac false + .dirac true) = r true - m true := by
  rw [augmentedMean, integral_add_measure .of_finite .of_finite,
    integral_add_measure .of_finite .of_finite]
  simp [support]

/-- The source and the target have the same two strata, with half of the mass in each. The weights
are `3/2` and `1/2`, so neither stratum balances, and the true regression is `2` in both. The error
depends on the candidate regression only through a difference between the strata. -/
private lemma error_of_imbalance (r : Bool → ℝ) :
    augmentedMean ((2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false)
        ((2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false) id
        (fun _ ↦ 2) r (fun x ↦ if x then 3 / 2 else 1 / 2) - 2 = (r false - r true) / 4 := by
  have h (b : Bool) : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac b) :=
    Measure.smul_finite _ (by simp)
  rw [augmentedMean, integral_add_measure .of_finite .of_finite,
    integral_add_measure .of_finite .of_finite]
  simp only [integral_smul_measure, integral_dirac]
  simp
  ring

/-- **Errors can cancel.** The regression `1` is wrong in both strata, and neither stratum balances,
but the adjusted mean is correct. So the condition of `augmentedMean_eq_sum` is sufficient, and not
necessary. -/
theorem no_bias_of_cancellation :
    augmentedMean ((2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false)
        ((2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false) id
        (fun _ ↦ 2) (fun _ ↦ 1) (fun x ↦ if x then 3 / 2 else 1 / 2) = (2 : ℝ) := by
  have h := error_of_imbalance fun _ ↦ 1
  linarith

/-- **The sensitivity bound is attained.** The regression is off by one in each stratum, with
opposite signs. The imbalances are `1/4` and `-1/4`, so the bound of
`norm_augmentedMean_sub_sum_le` is `1/2`, and this is the error. -/
theorem bias_eq_sensitivity_bound :
    augmentedMean ((2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false)
        ((2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false) id
        (fun _ ↦ 2) (fun x ↦ if x then 1 else 3) (fun x ↦ if x then 3 / 2 else 1 / 2) - 2 =
      (1 / 2 : ℝ) := by
  have h := error_of_imbalance fun x ↦ if x then 1 else 3
  norm_num at h ⊢
  linarith

end Counterexamples

end MathEconLib.Examples.Econometrics.DoublyRobust
