/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

import MathEconLibExamples.Probability.QuadraticPayoff

/-!
# Regression tests for the second fundamental theorem

Check the zero-period boundary, with and without information beyond the trading dates, and the
excluded endpoint in the quadratic-payoff example.
-/

open MeasureTheory ProbabilityTheory

namespace MathEconLibTest.MartingaleRepresentationExamples

open MathEconLib.Examples.QuadraticPayoff

-- No trade is needed to replicate on a singleton support, even with no trading dates.
example (x : ℝ) :
    ∃! Q : Measure ℝ, IsProbabilityMeasure Q ∧ Q ≪ Measure.dirac x ∧ Measure.dirac x ≪ Q ∧
      Martingale (fun t ↦ price (min t 0)) information Q := by
  have hM : Martingale (fun t ↦ price (min t 0)) information (Measure.dirac x) := by
    simp only [Nat.min_zero]
    exact martingale_const _ _ 0
  apply (existsUnique_equivalent_martingale_iff
    ⟨Measure.dirac x, inferInstance, Measure.AbsolutelyContinuous.rfl,
      Measure.AbsolutelyContinuous.rfl, hM⟩).2
  intro y _
  exact ⟨y x, 0, fun _ ht ↦ (Nat.not_lt_zero _ ht).elim, by simp [Filter.EventuallyEq]⟩

-- The same trading opportunities cannot span a continuous draw, even with one trade.
example :
    ¬∃! Q : Measure ℝ, IsProbabilityMeasure Q ∧ Q ≪ gaussianReal 0 1 ∧ gaussianReal 0 1 ≪ Q ∧
      Martingale (fun t ↦ price (min t 1)) information Q :=
  not_unique_finite_horizon price information 1

-- Check values arbitrarily close to zero and above the reference value.
example (c : ℝ) (hc : 0 < c) :
    ∃ Q : Measure ℝ, IsProbabilityMeasure Q ∧ Q ≪ gaussianReal 0 1 ∧ gaussianReal 0 1 ≪ Q ∧
      Martingale (fun t ↦ price (min t 1)) information Q ∧
      Integrable (fun x ↦ x ^ 2) Q ∧ (∫ x, x ^ 2 ∂Q) = c :=
  (exists_value_square_iff c).mpr hc

example :
    ¬∃ Q : Measure ℝ, IsProbabilityMeasure Q ∧ Q ≪ gaussianReal 0 1 ∧ gaussianReal 0 1 ≪ Q ∧
      Martingale (fun t ↦ price (min t 1)) information Q ∧
      Integrable (fun x ↦ x ^ 2) Q ∧ (∫ x, x ^ 2 ∂Q) = 0 := by
  rw [exists_value_square_iff]
  exact lt_irrefl _

-- With no trading dates, every claim measurable at date zero is constant, hence attainable by cash,
-- and a martingale law exists. Uniqueness still fails, since laws are compared on the σ-algebra of
-- the draw and not on the information at date zero.
example :
    (∀ y : ℝ → ℝ, StronglyMeasurable[information 0] y → ∃ a : ℝ, y = fun _ ↦ a) ∧
    (∃ Q : Measure ℝ, IsProbabilityMeasure Q ∧ Q ≪ gaussianReal 0 1 ∧ gaussianReal 0 1 ≪ Q ∧
      Martingale (fun t ↦ price (min t 0)) information Q) ∧
    ¬∃! Q : Measure ℝ, IsProbabilityMeasure Q ∧ Q ≪ gaussianReal 0 1 ∧ gaussianReal 0 1 ≪ Q ∧
      Martingale (fun t ↦ price (min t 0)) information Q := by
  refine ⟨fun y hy ↦ stronglyMeasurable_bot_iff.mp hy,
    ⟨gaussianReal 0 1, inferInstance, Measure.AbsolutelyContinuous.rfl,
      Measure.AbsolutelyContinuous.rfl, ?_⟩, not_unique_finite_horizon price information 0⟩
  simp only [Nat.min_zero]
  exact martingale_const _ _ 0

end MathEconLibTest.MartingaleRepresentationExamples
