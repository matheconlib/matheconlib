/-
Copyright (c) 2026 Jingyuan Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingyuan Li
-/
module

public import MathEconLib

/-!
# Likelihood-ratio density bridge through the public import

Compile-time pins for the upper-set comparison, the probability-measure lemma and the density
bridge to `StochasticLE`. The file imports only the public root `MathEconLib`, so a missing
export or public dependency fails the build. The legacy real-line tail theorem is pinned with its
exact original signature, including the `[SigmaFinite μ]` argument. The checked posted-price
application is in `MathEconLibExamples/ValueDistribution/StochasticDominance.lean`.
-/

@[expose] public noncomputable section

open MeasureTheory

universe u

namespace MathEconLibTest.LikelihoodRatioDensity

/-! ### Pins -/

example : ∀ {α : Type u} [MeasurableSpace α] [LinearOrder α] {μ : Measure α} {p q : α → ℝ},
    LikelihoodRatioLEOn p q → Integrable p μ → Integrable q μ →
    ∀ {s : Set α}, MeasurableSet s → IsUpperSet s →
      (∫ x in s, p x ∂μ) * (∫ x, q x ∂μ) ≤ (∫ x in s, q x ∂μ) * (∫ x, p x ∂μ) :=
  @LikelihoodRatioLEOn.setIntegral_mul_integral_le

example : ∀ {α : Type u} [MeasurableSpace α] {μ : Measure α} {p : α → ℝ},
    0 ≤ᵐ[μ] p → Integrable p μ → ∫ x, p x ∂μ = 1 →
      IsProbabilityMeasure (μ.withDensity fun x => ENNReal.ofReal (p x)) :=
  @MathEconLib.isProbabilityMeasure_withDensity_ofReal

example : ∀ {α : Type u} [MeasurableSpace α] [LinearOrder α] {μ : Measure α} {p q : α → ℝ},
    LikelihoodRatioLEOn p q → 0 ≤ᵐ[μ] p → 0 ≤ᵐ[μ] q → Integrable p μ → Integrable q μ →
    ∫ x, p x ∂μ = 1 → ∫ x, q x ∂μ = 1 →
      MathEconLib.StochasticLE (μ.withDensity fun x => ENNReal.ofReal (p x))
        (μ.withDensity fun x => ENNReal.ofReal (q x)) :=
  @LikelihoodRatioLEOn.stochasticLE_withDensity

/-- The legacy real-line tail theorem keeps its exact signature. -/
example : ∀ {μ : Measure ℝ} [SigmaFinite μ] {p q : ℝ → ℝ}, LikelihoodRatioLE p q →
    Integrable p μ → Integrable q μ → ∀ t : ℝ,
      (∫ x in Set.Ioi t, p x ∂μ) * (∫ x, q x ∂μ) ≤
        (∫ x in Set.Ioi t, q x ∂μ) * (∫ x, p x ∂μ) :=
  @setIntegral_Ioi_mul_integral_le_of_likelihoodRatioLE

end MathEconLibTest.LikelihoodRatioDensity
