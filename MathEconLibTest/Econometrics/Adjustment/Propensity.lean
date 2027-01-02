/-
Copyright (c) 2027 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

import MathEconLib

/-!
# Density ratios from propensity scores: API pins

This client imports only the public `MathEconLib` umbrella.
-/

-- This module contains only `example`s.
set_option linter.privateModule false

open MeasureTheory MathEconLib.Adjustment

namespace MathEconLibTest.Econometrics.Adjustment.Propensity

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] {μ : Measure Ω} [IsFiniteMeasure μ]
  {X : Ω → 𝒳} {S T : Set Ω} {e f : 𝒳 → ℝ}

-- Two groups of any sizes, which may overlap. Overlap is one-sided.
example (hX : Measurable X) (hS : MeasurableSet S) (hT : MeasurableSet T) (he : Measurable e)
    (hf : Measurable f)
    (source : μ[S.indicator 1 | MeasurableSpace.comap X inferInstance] =ᵐ[μ] fun ω ↦ e (X ω))
    (target : μ[T.indicator 1 | MeasurableSpace.comap X inferInstance] =ᵐ[μ] fun ω ↦ f (X ω))
    (overlap : ∀ᵐ ω ∂μ, 0 < f (X ω) → 0 < e (X ω)) :
    (μ.restrict T).map X ≪ (μ.restrict S).map X ∧
      (fun x ↦ (((μ.restrict T).map X).rnDeriv ((μ.restrict S).map X) x).toReal)
        =ᵐ[(μ.restrict S).map X] fun x ↦ f x / e x :=
  ⟨map_restrict_absolutelyContinuous hX hS hT he hf source target overlap,
    rnDeriv_map_restrict hX hS hT he hf source target overlap⟩

-- The odds. The propensity score may be zero in some strata.
example (hX : Measurable X) (hT : MeasurableSet T) (hf : Measurable f)
    (target : μ[T.indicator 1 | MeasurableSpace.comap X inferInstance] =ᵐ[μ] fun ω ↦ f (X ω))
    (overlap : ∀ᵐ ω ∂μ, f (X ω) < 1) :
    (μ.restrict T).map X ≪ (μ.restrict Tᶜ).map X ∧
      (fun x ↦ (((μ.restrict T).map X).rnDeriv ((μ.restrict Tᶜ).map X) x).toReal)
        =ᵐ[(μ.restrict Tᶜ).map X] fun x ↦ f x / (1 - f x) :=
  ⟨map_restrict_absolutelyContinuous_compl hX hT hf target overlap,
    rnDeriv_map_restrict_compl hX hT hf target overlap⟩

-- The inverse propensity score, for a mean in the whole population.
example (hX : Measurable X) (hS : MeasurableSet S) (he : Measurable e)
    (source : μ[S.indicator 1 | MeasurableSpace.comap X inferInstance] =ᵐ[μ] fun ω ↦ e (X ω))
    (overlap : ∀ᵐ ω ∂μ, 0 < e (X ω)) :
    μ.map X ≪ (μ.restrict S).map X ∧
      (fun x ↦ ((μ.map X).rnDeriv ((μ.restrict S).map X) x).toReal)
        =ᵐ[(μ.restrict S).map X] fun x ↦ 1 / e x :=
  ⟨map_absolutelyContinuous_map_restrict hX hS he source overlap,
    rnDeriv_map_map_restrict hX hS he source overlap⟩

-- With a correct weight or regression in each stratum, the odds give the untreated outcome of the
-- treated, as a total. Dividing by the size of the treated group is left to the application.
example {Y : Ω → ℝ} {m r w : 𝒳 → ℝ} (hX : Measurable X) (hT : MeasurableSet T) (hf : Measurable f)
    (target : μ[T.indicator 1 | MeasurableSpace.comap X inferInstance] =ᵐ[μ] fun ω ↦ f (X ω))
    (overlap : ∀ᵐ ω ∂μ, f (X ω) < 1)
    (residual : ∫ ω in Tᶜ, w (X ω) • (Y ω - m (X ω)) ∂μ = 0)
    (hwY : IntegrableOn (fun ω ↦ w (X ω) • (Y ω - m (X ω))) Tᶜ μ)
    (hm : Integrable m ((μ.restrict T).map X)) (hr : Integrable r ((μ.restrict T).map X))
    (correct : ∀ᵐ x ∂(μ.restrict Tᶜ).map X, w x = f x / (1 - f x) ∨ r x = m x) :
    augmentedMean ((μ.restrict T).map X) (μ.restrict Tᶜ) X Y r w =
      ∫ x, m x ∂(μ.restrict T).map X :=
  augmentedMean_eq hX.aemeasurable
    (map_restrict_absolutelyContinuous_compl hX hT hf target overlap)
    (rnDeriv_map_restrict_compl hX hT hf target overlap) residual hwY hm hr correct

end MathEconLibTest.Econometrics.Adjustment.Propensity
