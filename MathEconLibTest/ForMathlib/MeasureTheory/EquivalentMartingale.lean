/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

import MathEconLibExamples.Probability.EquivalentMartingale

/-!
# Regression tests for the discrete-time fundamental theorem

Pin the two strategy classes in the finite-horizon statements. Check that a positive payment
outside the support creates no arbitrage and that the same payment becomes an arbitrage
when those states receive positive probability.
-/

open MeasureTheory
open scoped InnerProductSpace

namespace MathEconLibTest.EquivalentMartingale

section General

variable {Ω F : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  (P : Measure Ω) [IsProbabilityMeasure P] (𝓕 : Filtration ℕ m) {S : ℕ → Ω → F} {T : ℕ}

example (hS : ∀ t ≤ T, StronglyMeasurable[𝓕 t] (S t)) :
    (∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      Martingale (fun t ↦ S (min t T)) 𝓕 Q) ↔
    ∀ h : ℕ → Ω → F, (∀ t < T, StronglyMeasurable[𝓕 t] (h t)) →
      0 ≤ᵐ[P] (fun ω ↦ ∑ t ∈ Finset.range T, ⟪h t ω, S (t + 1) ω - S t ω⟫_ℝ) →
      (fun ω ↦ ∑ t ∈ Finset.range T, ⟪h t ω, S (t + 1) ω - S t ω⟫_ℝ) =ᵐ[P] 0 :=
  exists_equivalent_martingale_iff hS

example (hS : ∀ t ≤ T, StronglyMeasurable[𝓕 t] (S t))
    (hna : ∀ h : ℕ → Ω → F, (∀ t < T, StronglyMeasurable[𝓕 t] (h t)) →
      (∀ t < T, ∀ ω, ‖h t ω‖ ≤ 1) →
      0 ≤ᵐ[P] (fun ω ↦ ∑ t ∈ Finset.range T, ⟪h t ω, S (t + 1) ω - S t ω⟫_ℝ) →
      (fun ω ↦ ∑ t ∈ Finset.range T, ⟪h t ω, S (t + 1) ω - S t ω⟫_ℝ) =ᵐ[P] 0) :
    ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      Martingale (fun t ↦ S (min t T)) 𝓕 Q ∧ ∃ C : ENNReal, C ≠ ⊤ ∧ Q ≤ C • P :=
  exists_equivalent_martingale_le_smul hS hna

end General

open MathEconLib.Examples.GeometricMarket

-- The same free terminal payment is harmless under a point mass and violates no arbitrage
-- under the geometric law. The trading rule stays fixed.
example :
    let x (t n : ℕ) : ℝ := if t = 0 then 0 else n
    let prices (P : Measure ℕ) := ∃ Q : Measure ℕ,
      IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧ Martingale (fun t ↦ x (min t 1)) information Q
    prices (Measure.dirac 0) ∧ ¬prices law := by
  intro x prices
  have hx (t : ℕ) (_ht : t ≤ 1) : StronglyMeasurable[information t] (x t) := by
    cases t with
    | zero => exact stronglyMeasurable_const
    | succ t =>
      change StronglyMeasurable (x (t + 1))
      exact (measurable_of_countable _).stronglyMeasurable
  constructor
  · unfold prices
    rw [exists_equivalent_martingale_iff hx]
    intro h _ _
    simp [Filter.EventuallyEq, x]
  · unfold prices
    rw [exists_equivalent_martingale_iff hx]
    intro h
    have hz := h (fun _ _ ↦ 1) (fun _ _ ↦ stronglyMeasurable_const)
      (ae_of_all _ fun n ↦ by simp [x])
    have h1 := ae_iff_of_countable.mp hz 1 (law_singleton_ne_zero 1)
    norm_num [Real.inner_apply, x] at h1

end MathEconLibTest.EquivalentMartingale
