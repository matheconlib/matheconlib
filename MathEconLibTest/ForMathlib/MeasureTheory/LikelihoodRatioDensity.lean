/-
Copyright (c) 2026 Jingyuan Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingyuan Li
-/
module

public import MathEconLib
public import MathEconLibExamples.ValueDistribution.StochasticDominance

/-!
# Likelihood-ratio density bridge through the public import

Compile-time pins, reached through the public root `MathEconLib`, for the upper-set
comparison, the probability-measure lemma and the density bridge to `StochasticLE`. The legacy
real-line tail theorem is pinned with its exact original signature, including the
`[SigmaFinite μ]` argument. The example is the posted-price pair from
`MathEconLibExamples/ValueDistribution/StochasticDominance.lean`, which the root does not export,
so it is imported separately. Against `δ₀ + δ₁`, the densities `(1, 0)` and `(1/2, 1/2)` are
likelihood-ratio ordered, and the bridge orders the induced laws.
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

/-! ### The posted-price pair -/

open MathEconLib.ValueDistribution.StochasticDominanceExamples in
/-- The density bridge orders the point mass at `0` below the fair coin on `{0, 1}`. -/
example : MathEconLib.StochasticLE (zeroValue : Measure ℝ) (coinValue : Measure ℝ) :=
  zeroValue_stochasticLE_coinValue_of_likelihoodRatio

open MathEconLib.ValueDistribution.StochasticDominanceExamples in
/-- Demand at price `1` is `0` and `1/2`. -/
example : zeroValue.probAtLeast 1 = 0 ∧ coinValue.probAtLeast 1 = 1 / 2 :=
  (probAtLeast_one_of_likelihoodRatio).2

end MathEconLibTest.LikelihoodRatioDensity
