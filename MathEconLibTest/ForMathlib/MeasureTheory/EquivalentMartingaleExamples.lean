/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

import MathEconLibExamples.Probability.EquivalentMartingale

/-!
# Regressions for the discrete-time fundamental theorem

Check the effect of a change in support and the integrability condition on the centering weight.
-/

open MeasureTheory
open scoped InnerProductSpace

namespace MathEconLibTest.EquivalentMartingaleExamples

open MathEconLib.Examples.GeometricMarket

-- The same free terminal payment is harmless under a point mass and creates an arbitrage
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

-- The constant weight one passes every integral test by totalization.
-- The integrability requirement excludes it.
example :
    (∀ g : ℕ → ℝ, StronglyMeasurable[information 0] g →
      ∫ n, g n • ((1 : ℝ) • payoff n) ∂law = 0) ∧
    ¬Integrable (fun n ↦ (1 : ℝ) • payoff n) law := by
  simp only [one_smul]
  refine ⟨?_, not_integrable_payoff⟩
  intro g hg
  obtain ⟨c, rfl⟩ := stronglyMeasurable_bot_iff.mp (show StronglyMeasurable[⊥] g from hg)
  rw [integral_smul, integral_undef not_integrable_payoff, smul_zero]

end MathEconLibTest.EquivalentMartingaleExamples
