/-
Copyright (c) 2026 Jingyuan Li, Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingyuan Li, Sven Hardy Benson
-/
module

import MathEconLib

/-!
# First-order stochastic dominance for finite lotteries: API pins

This client imports only the public `MathEconLib` umbrella. The pins fix the statements agreed in
#422: the bridge from `probEvent` to `toMeasure`, the upper-set and expected-utility
characterizations of `StochasticLE p.toMeasure q.toMeasure`, the direction of the finite CDF
results for measures and for finite lotteries, and the sure-outcome and mixture lemmas. Under
`StochasticLE p.toMeasure q.toMeasure`, upper sets and expectations are larger under `q`, and the
CDF is larger under `p`.

Numerical applications live in `MathEconLibExamples/Probability/StochasticDominance.lean`.
-/

open MeasureTheory Set MathEconLib MathEconLib.Probability

universe u

namespace MathEconLibTest.FinDistStochasticDominance

/-! ## Measure-level CDF result on a finite linear order -/

example : ∀ {β : Type u} [MeasurableSpace β] [LinearOrder β] [Finite β]
    [MeasurableSingletonClass β] {μ ν : Measure β} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν], StochasticLE μ ν ↔ ∀ a, ν (Iic a) ≤ μ (Iic a) :=
  @stochasticLE_iff_forall_measure_Iic_le_of_finite

/-! ## Event probabilities and the induced measure -/

example : ∀ {α : Type u} [Fintype α] [MeasurableSpace α] (d : FinDist α) {e : Set α}
    [DecidablePred (· ∈ e)], MeasurableSet e → d.toMeasure e = ENNReal.ofReal (d.probEvent e) :=
  @FinDist.toMeasure_apply

example : ∀ {α : Type u} [Fintype α] [MeasurableSpace α] (d : FinDist α) {e : Set α}
    [DecidablePred (· ∈ e)], MeasurableSet e → d.toMeasure.real e = d.probEvent e :=
  @FinDist.toMeasure_real_apply

/-! ## Characterizations -/

example : ∀ {α : Type u} [Fintype α] [MeasurableSpace α] [Preorder α]
    [MeasurableSingletonClass α] {p q : FinDist α},
    StochasticLE p.toMeasure q.toMeasure ↔
      ∀ (s : Set α) [DecidablePred (· ∈ s)], IsUpperSet s → p.probEvent s ≤ q.probEvent s :=
  @FinDist.stochasticLE_toMeasure_iff_probEvent_le

example : ∀ {α : Type u} [Fintype α] [MeasurableSpace α] [Preorder α]
    [MeasurableSingletonClass α] {p q : FinDist α},
    StochasticLE p.toMeasure q.toMeasure ↔
      ∀ u : α → ℝ, Monotone u → p.expect u ≤ q.expect u :=
  @FinDist.stochasticLE_toMeasure_iff_expect_le

/-- The CDF direction: the CDF of the larger lottery `q` lies below the CDF of `p`. -/
example : ∀ {α : Type u} [Fintype α] [MeasurableSpace α] [LinearOrder α]
    [MeasurableSingletonClass α] {p q : FinDist α},
    StochasticLE p.toMeasure q.toMeasure ↔ ∀ a, q.probEvent (Iic a) ≤ p.probEvent (Iic a) :=
  @FinDist.stochasticLE_toMeasure_iff_probEvent_Iic_le

/-! ## Sure outcomes and mixtures -/

example : ∀ {α : Type u} [Fintype α] [MeasurableSpace α] [Preorder α]
    [MeasurableSingletonClass α] [DecidableEq α] {a b : α},
    StochasticLE (FinDist.pure a).toMeasure (FinDist.pure b).toMeasure ↔ a ≤ b :=
  @FinDist.stochasticLE_toMeasure_pure_iff

example : ∀ {α : Type u} [Fintype α] [MeasurableSpace α] [Preorder α]
    [MeasurableSingletonClass α] {p₁ p₂ q₁ q₂ : FinDist α} (t : unitInterval),
    StochasticLE p₁.toMeasure q₁.toMeasure → StochasticLE p₂.toMeasure q₂.toMeasure →
      StochasticLE (FinDist.mixture t p₁ p₂).toMeasure (FinDist.mixture t q₁ q₂).toMeasure :=
  @FinDist.stochasticLE_toMeasure_mixture

/-! ## Weighted association -/

example : ∀ {α : Type u} [Fintype α] (d : FinDist α) {f g : α → ℝ},
    MonovaryOn f g d.support → d.expect f * d.expect g ≤ d.expect (fun a ↦ f a * g a) :=
  @FinDist.mul_expect_le_expect_mul_of_monovaryOn

example : ∀ {α : Type u} [Fintype α] [LinearOrder α] (d : FinDist α) {f g : α → ℝ},
    Monotone f → Monotone g → d.expect f * d.expect g ≤ d.expect (fun a ↦ f a * g a) := by
  intros
  apply FinDist.mul_expect_le_expect_mul_of_monotone <;> assumption

/-! ## Shared likelihood-ratio algebra and exact legacy signatures -/

example : (ℝ → ℝ) → (ℝ → ℝ) → Prop := LikelihoodRatioLE

example : ∀ p : ℝ → ℝ, LikelihoodRatioLE p p := @LikelihoodRatioLE.refl

example : ∀ {p q : ℝ → ℝ}, LikelihoodRatioLE p q → ∀ {c d : ℝ},
    0 ≤ c → 0 ≤ d → LikelihoodRatioLE (fun x => c * p x) (fun x => d * q x) :=
  @LikelihoodRatioLE.const_mul

example : ∀ {p r : ℝ → ℝ}, 0 ≤ p → Monotone r →
    LikelihoodRatioLE p (fun x => r x * p x) :=
  @LikelihoodRatioLE.of_monotone_mul

example : ∀ {p q g : ℝ → ℝ}, LikelihoodRatioLE p q → Monotone g → ∀ x y : ℝ,
    0 ≤ (g x - g y) * (q x * p y - p x * q y) :=
  @LikelihoodRatioLE.sub_mul_sub_nonneg

example {p q : ℝ → ℝ} : LikelihoodRatioLE p q ↔
    ∀ ⦃x y : ℝ⦄, x ≤ y → q x * p y ≤ q y * p x := Iff.rfl

example : ∀ {α : Type u} [Preorder α], (α → ℝ) → (α → ℝ) → Prop :=
  @LikelihoodRatioLEOn

example : ∀ {α : Type u} [LinearOrder α] {p q g : α → ℝ},
    LikelihoodRatioLEOn p q → Monotone g → ∀ x y : α,
    0 ≤ (g x - g y) * (q x * p y - p x * q y) :=
  @LikelihoodRatioLEOn.sub_mul_sub_nonneg

example : ∀ {α : Type u} [Preorder α] (p : α → ℝ), LikelihoodRatioLEOn p p :=
  @LikelihoodRatioLEOn.refl

example : ∀ {α : Type u} [Preorder α] {p q : α → ℝ}, LikelihoodRatioLEOn p q →
    ∀ {c d : ℝ}, 0 ≤ c → 0 ≤ d → LikelihoodRatioLEOn (fun x => c * p x) (fun x => d * q x) :=
  @LikelihoodRatioLEOn.const_mul

example : ∀ {α : Type u} [Preorder α] {p r : α → ℝ}, 0 ≤ p → Monotone r →
    LikelihoodRatioLEOn p (fun x => r x * p x) :=
  @LikelihoodRatioLEOn.of_monotone_mul

example : ∀ {α : Type u} [Fintype α] [MeasurableSpace α] [LinearOrder α]
    [MeasurableSingletonClass α] {p q : FinDist α},
    LikelihoodRatioLEOn p.pmf q.pmf → StochasticLE p.toMeasure q.toMeasure :=
  @FinDist.stochasticLE_toMeasure_of_likelihoodRatioLE

end MathEconLibTest.FinDistStochasticDominance
