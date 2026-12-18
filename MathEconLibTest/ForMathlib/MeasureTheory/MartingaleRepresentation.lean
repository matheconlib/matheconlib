/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module


import MathEconLibExamples.Probability.QuadraticPayoff

/-!
# Regression tests for the second fundamental theorem

Check arbitrary claims and unrestricted positions, the support bound, the zero-period
boundary, and the excluded endpoint in the quadratic-payoff example.
-/

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace MathEconLibTest.MartingaleRepresentation

section General

variable {Ω F : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {𝓕 : Filtration ℕ m} {P : Measure Ω} {S : ℕ → Ω → F} {T : ℕ}

example (hex : ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
    Martingale (fun n ↦ S (min n T)) 𝓕 Q) :
    (∃! Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      Martingale (fun n ↦ S (min n T)) 𝓕 Q) ↔
    ∀ y : Ω → ℝ, Measurable y → ∃ (a : ℝ) (h : ℕ → Ω → F),
      (∀ t < T, StronglyMeasurable[𝓕 t] (h t)) ∧
      y =ᵐ[P] fun ω ↦ a + ∑ t ∈ Finset.range T, ⟪h t ω, S (t + 1) ω - S t ω⟫_ℝ :=
  existsUnique_equivalent_martingale_iff hex

example (hu : ∃! Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
    Martingale (fun n ↦ S (min n T)) 𝓕 Q) {Y : Ω → ℝ} (hY : Measurable Y) :
    (P.map Y).support.encard ≤ ↑((Module.finrank ℝ F + 1) ^ T) :=
  encard_support_map_le_of_existsUnique_equivalent_martingale hu hY

end General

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

end MathEconLibTest.MartingaleRepresentation
