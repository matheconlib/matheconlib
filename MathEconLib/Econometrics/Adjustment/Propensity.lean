/-
Copyright (c) 2027 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Density ratios from propensity scores

Let `S` and `T` be two groups in one population, with propensity scores `e` and `f`: the conditional
probabilities of membership given the covariates. The density of the covariates in `T` relative to
`S` is `f / e`. The groups may overlap or exhaust the population, as when `T` is everyone. Here the
law of each group is the restriction of the population law, so its total mass is the size of the
group. For normalized group laws, multiply `f / e` by the size of `S` over the size of `T`.

Overlap is needed only where the target has mass: `0 < f` implies `0 < e`.

For a target group and its complement, such as the treated and the untreated, the ratio is the odds
`f / (1 - f)`, and overlap means `f < 1`. No lower bound on `f` is needed.

When the target is the whole population, as for an average potential outcome or a mean with missing
outcomes, the ratio is one over the propensity score of the source, and overlap means `0 < e`.

## Main statements

* `MathEconLib.Adjustment.map_restrict_eq_withDensity`: the covariate law of a group has the
  propensity score as its density.
* `MathEconLib.Adjustment.map_restrict_absolutelyContinuous`: overlap.
* `MathEconLib.Adjustment.rnDeriv_map_restrict`: the density ratio is the ratio of propensity
  scores.
* `MathEconLib.Adjustment.map_restrict_absolutelyContinuous_compl`,
  `MathEconLib.Adjustment.rnDeriv_map_restrict_compl`: overlap and the odds, when the source is the
  complement of the target.
* `MathEconLib.Adjustment.map_absolutelyContinuous_map_restrict`,
  `MathEconLib.Adjustment.rnDeriv_map_map_restrict`: overlap and the inverse propensity score, when
  the target is the whole population.

## References

* P. R. Rosenbaum and D. B. Rubin (1983), "The Central Role of the Propensity Score in Observational
  Studies for Causal Effects", *Biometrika* **70**(1), 41–55.
  [DOI: 10.1093/biomet/70.1.41](https://doi.org/10.1093/biomet/70.1.41)
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace MathEconLib.Adjustment

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] {μ : Measure Ω} [IsFiniteMeasure μ]
  {X : Ω → 𝒳} {S T : Set Ω} {e f : 𝒳 → ℝ}

/-- The covariate law of a group is the population law of the covariates, weighted by the propensity
score. -/
theorem map_restrict_eq_withDensity (hX : Measurable X) (hS : MeasurableSet S) (he : Measurable e)
    (propensity : μ[S.indicator 1 | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
      fun ω ↦ e (X ω)) :
    (μ.restrict S).map X = (μ.map X).withDensity fun x ↦ ENNReal.ofReal (e x) := by
  have hle : MeasurableSpace.comap X inferInstance ≤ (inferInstance : MeasurableSpace Ω) :=
    hX.comap_le
  have hi : Integrable (S.indicator (1 : Ω → ℝ)) μ := (integrable_const (1 : ℝ)).indicator hS
  have h0 : ∀ᵐ ω ∂μ, 0 ≤ e (X ω) := by
    filter_upwards [propensity, condExp_nonneg (m := MeasurableSpace.comap X inferInstance)
      (ae_of_all μ fun ω ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) ω :
        0 ≤ᵐ[μ] S.indicator (1 : Ω → ℝ))] with ω h1 h2
    rwa [← h1]
  ext A hA
  rw [Measure.map_apply hX hA, Measure.restrict_apply (hX hA), withDensity_apply _ hA,
    setLIntegral_map hA he.ennreal_ofReal hX,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_condExp.congr propensity).integrableOn
      (ae_restrict_of_ae h0),
    ← setIntegral_congr_ae (hX hA) (propensity.mono fun ω h _ ↦ h),
    setIntegral_condExp hle hi ⟨A, hA, rfl⟩, setIntegral_indicator hS]
  simp [Measure.real, inter_comm]

/-- The covariate law of the target group is that of the source group, weighted by the ratio of
propensity scores. -/
theorem map_restrict_eq_withDensity_div (hX : Measurable X) (hS : MeasurableSet S)
    (hT : MeasurableSet T) (he : Measurable e) (hf : Measurable f)
    (source : μ[S.indicator 1 | MeasurableSpace.comap X inferInstance] =ᵐ[μ] fun ω ↦ e (X ω))
    (target : μ[T.indicator 1 | MeasurableSpace.comap X inferInstance] =ᵐ[μ] fun ω ↦ f (X ω))
    (overlap : ∀ᵐ ω ∂μ, 0 < f (X ω) → 0 < e (X ω)) :
    (μ.restrict T).map X =
      ((μ.restrict S).map X).withDensity fun x ↦ ENNReal.ofReal (f x / e x) := by
  rw [map_restrict_eq_withDensity hX hS he source, map_restrict_eq_withDensity hX hT hf target,
    ← withDensity_mul _ he.ennreal_ofReal (g := fun x ↦ ENNReal.ofReal (f x / e x))
      (hf.div he).ennreal_ofReal]
  refine withDensity_congr_ae ((ae_map_iff hX.aemeasurable
    (measurableSet_eq_fun hf.ennreal_ofReal
      (he.ennreal_ofReal.mul (hf.div he).ennreal_ofReal))).2 ?_)
  filter_upwards [overlap] with ω h
  rcases le_or_gt (f (X ω)) 0 with h0 | h0
  · rcases le_or_gt (e (X ω)) 0 with h1 | h1
    · simp [ENNReal.ofReal_of_nonpos h0, ENNReal.ofReal_of_nonpos h1]
    · simp [ENNReal.ofReal_of_nonpos h0, ENNReal.ofReal_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg h0 h1.le)]
  · simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (h h0).le, Pi.div_apply, mul_div_cancel₀ _ (h h0).ne']

/-- **Overlap from propensity scores.** -/
theorem map_restrict_absolutelyContinuous (hX : Measurable X) (hS : MeasurableSet S)
    (hT : MeasurableSet T) (he : Measurable e) (hf : Measurable f)
    (source : μ[S.indicator 1 | MeasurableSpace.comap X inferInstance] =ᵐ[μ] fun ω ↦ e (X ω))
    (target : μ[T.indicator 1 | MeasurableSpace.comap X inferInstance] =ᵐ[μ] fun ω ↦ f (X ω))
    (overlap : ∀ᵐ ω ∂μ, 0 < f (X ω) → 0 < e (X ω)) :
    (μ.restrict T).map X ≪ (μ.restrict S).map X := by
  rw [map_restrict_eq_withDensity_div hX hS hT he hf source target overlap]
  exact withDensity_absolutelyContinuous _ _

/-- **The density ratio is the ratio of propensity scores.** -/
theorem rnDeriv_map_restrict (hX : Measurable X) (hS : MeasurableSet S)
    (hT : MeasurableSet T) (he : Measurable e) (hf : Measurable f)
    (source : μ[S.indicator 1 | MeasurableSpace.comap X inferInstance] =ᵐ[μ] fun ω ↦ e (X ω))
    (target : μ[T.indicator 1 | MeasurableSpace.comap X inferInstance] =ᵐ[μ] fun ω ↦ f (X ω))
    (overlap : ∀ᵐ ω ∂μ, 0 < f (X ω) → 0 < e (X ω)) :
    (fun x ↦ (((μ.restrict T).map X).rnDeriv ((μ.restrict S).map X) x).toReal)
      =ᵐ[(μ.restrict S).map X] fun x ↦ f x / e x := by
  have hn (g : 𝒳 → ℝ) (U : Set Ω) (hg : μ[U.indicator 1 | MeasurableSpace.comap X inferInstance]
      =ᵐ[μ] fun ω ↦ g (X ω)) : ∀ᵐ ω ∂μ, 0 ≤ g (X ω) := by
    filter_upwards [hg, condExp_nonneg (m := MeasurableSpace.comap X inferInstance)
      (ae_of_all μ fun ω ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) ω :
        0 ≤ᵐ[μ] U.indicator (1 : Ω → ℝ))] with ω h1 h2
    rwa [← h1]
  have h0 : ∀ᵐ x ∂(μ.restrict S).map X, 0 ≤ f x / e x := by
    refine (ae_map_iff hX.aemeasurable (measurableSet_le measurable_const (hf.div he))).2 ?_
    filter_upwards [ae_restrict_of_ae (hn e S source), ae_restrict_of_ae (hn f T target)]
      with ω h1 h2 using div_nonneg h2 h1
  rw [map_restrict_eq_withDensity_div hX hS hT he hf source target overlap]
  filter_upwards [Measure.rnDeriv_withDensity ((μ.restrict S).map X)
    (hf.div he).ennreal_ofReal, h0] with x h1 h2
  exact (congrArg ENNReal.toReal h1).trans (ENNReal.toReal_ofReal h2)

/-- The propensity score of the complement of a group. -/
private lemma condExp_indicator_compl (hX : Measurable X) (hT : MeasurableSet T)
    (target : μ[T.indicator 1 | MeasurableSpace.comap X inferInstance] =ᵐ[μ] fun ω ↦ f (X ω)) :
    μ[Tᶜ.indicator (1 : Ω → ℝ) | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
      fun ω ↦ 1 - f (X ω) := by
  have h1 : Tᶜ.indicator (1 : Ω → ℝ) = (fun _ ↦ 1) - T.indicator 1 := by
    rw [indicator_compl]; rfl
  rw [h1]
  filter_upwards [condExp_sub (integrable_const (1 : ℝ)) ((integrable_const (1 : ℝ)).indicator hT)
    (MeasurableSpace.comap X inferInstance) (μ := μ), target] with ω h2 h3
  refine h2.trans ?_
  rw [Pi.sub_apply, condExp_const hX.comap_le]
  exact congrArg _ h3

/-- **Overlap for a group and its complement.** If the propensity score is below one, the complement
covers the group. -/
theorem map_restrict_absolutelyContinuous_compl (hX : Measurable X) (hT : MeasurableSet T)
    (hf : Measurable f)
    (target : μ[T.indicator 1 | MeasurableSpace.comap X inferInstance] =ᵐ[μ] fun ω ↦ f (X ω))
    (overlap : ∀ᵐ ω ∂μ, f (X ω) < 1) :
    (μ.restrict T).map X ≪ (μ.restrict Tᶜ).map X :=
  map_restrict_absolutelyContinuous hX hT.compl hT (measurable_const.sub hf) hf
    (condExp_indicator_compl hX hT target) target (overlap.mono fun _ h _ ↦ sub_pos.2 h)

/-- **The density ratio of a group to its complement is the odds.** With the treated as the target,
this is the weight on the untreated for the effect on the treated. -/
theorem rnDeriv_map_restrict_compl (hX : Measurable X) (hT : MeasurableSet T) (hf : Measurable f)
    (target : μ[T.indicator 1 | MeasurableSpace.comap X inferInstance] =ᵐ[μ] fun ω ↦ f (X ω))
    (overlap : ∀ᵐ ω ∂μ, f (X ω) < 1) :
    (fun x ↦ (((μ.restrict T).map X).rnDeriv ((μ.restrict Tᶜ).map X) x).toReal)
      =ᵐ[(μ.restrict Tᶜ).map X] fun x ↦ f x / (1 - f x) :=
  rnDeriv_map_restrict hX hT.compl hT (measurable_const.sub hf) hf
    (condExp_indicator_compl hX hT target) target (overlap.mono fun _ h _ ↦ sub_pos.2 h)

/-- The propensity score of the whole population is one. -/
private lemma condExp_indicator_univ (hX : Measurable X) :
    μ[univ.indicator (1 : Ω → ℝ) | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
      fun ω ↦ (fun _ ↦ 1 : 𝒳 → ℝ) (X ω) := by
  rw [indicator_univ]
  exact (condExp_const hX.comap_le (1 : ℝ)).eventuallyEq

/-- **Overlap for the whole population.** If the propensity score of a group is positive, the group
covers the population. -/
theorem map_absolutelyContinuous_map_restrict (hX : Measurable X) (hS : MeasurableSet S)
    (he : Measurable e)
    (source : μ[S.indicator 1 | MeasurableSpace.comap X inferInstance] =ᵐ[μ] fun ω ↦ e (X ω))
    (overlap : ∀ᵐ ω ∂μ, 0 < e (X ω)) :
    μ.map X ≪ (μ.restrict S).map X := by
  simpa only [Measure.restrict_univ] using map_restrict_absolutelyContinuous hX hS .univ he
    measurable_const source (condExp_indicator_univ hX) (overlap.mono fun _ h _ ↦ h)

/-- **The density ratio of the population to a group is the inverse propensity score.** With the
treated, or the observed, as the source, this is the weight for the mean outcome of everyone. -/
theorem rnDeriv_map_map_restrict (hX : Measurable X) (hS : MeasurableSet S) (he : Measurable e)
    (source : μ[S.indicator 1 | MeasurableSpace.comap X inferInstance] =ᵐ[μ] fun ω ↦ e (X ω))
    (overlap : ∀ᵐ ω ∂μ, 0 < e (X ω)) :
    (fun x ↦ ((μ.map X).rnDeriv ((μ.restrict S).map X) x).toReal)
      =ᵐ[(μ.restrict S).map X] fun x ↦ 1 / e x := by
  simpa only [Measure.restrict_univ] using rnDeriv_map_restrict hX hS .univ he
    measurable_const source (condExp_indicator_univ hX) (overlap.mono fun _ h _ ↦ h)

end MathEconLib.Adjustment
