/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

import MathEconLibExamples.Probability.ContinuousTrading

/-!
# Continuous trading and vanishing risk

The first test pins the norm on the payoff space and the quantifier over
all equivalent local martingale probabilities in the second theorem. The
examples distinguish an endpoint trade from interpolation and expected
payment from covering cost.
-/

open MeasureTheory ProbabilityTheory Set MathEconLib.Examples.InterpolatedPrice
open scoped ENNReal

namespace MathEconLibTest.VanishingRisk

example {Ω J : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration unitInterval m} {X : J → unitInterval → Ω → ℝ}
    (ha : ∀ j, StronglyAdapted 𝓕 (X j)) (hc : ∀ j ω, Continuous (fun t ↦ X j t ω)) :
    (∃! Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      ∀ j, Locally (fun Y ↦ Martingale Y 𝓕 Q) 𝓕 (X j) Q) ↔
    (∀ f : Lp ℝ ∞ P, 0 ≤ f → f ∈ closure (coveredCone 𝓕 P (localizedGains 𝓕 X)) → f = 0) ∧
    ∀ (Q : Measure Ω) (_ : IsProbabilityMeasure Q), Q ≪ P → P ≪ Q →
      (∀ j, Locally (fun Y ↦ Martingale Y 𝓕 Q) 𝓕 (X j) Q) →
        Dense (𝓕.tradingSpan (exitFamily X) Q : Set (Lp ℝ 1 Q)) :=
  existsUnique_equivalent_local_martingale_iff_noFreeLunchVanishingRisk_and_dense ha hc

example : (∀ t, (∫ ω, asset 1 () t ω ∂law) = 1) ∧
    (∃ Y ∈ localizedGains information (asset 1), ∀ ω, Y ⊤ ω = 1 / 2) ∧
    ¬NoFreeLunchVanishingRisk information law (localizedGains information (asset 1)) :=
  ⟨mean 1, midpoint_gain, mt (noFreeLunch_iff 1).mp one_ne_zero⟩

example : NoFreeLunchVanishingRisk information law (localizedGains information (asset 0)) ∧
    (∫ ω, ticket ω ∂law) = 1 / 2 ∧
    ∃ Q : Measure Bool, IsProbabilityMeasure Q ∧ Q ≪ law ∧ law ≪ Q ∧
      (∀ j, Locally (fun Y ↦ Martingale Y information Q) information (asset 0 j) Q) ∧
      9 / 10 < ∫ ω, ticket ω ∂Q := by
  refine ⟨(noFreeLunch_iff _).mpr rfl, ticket_mean, ?_⟩
  have h := mt (ticket_upper_bound (9 / 10)).mp (by norm_num)
  push Not at h
  exact h

end MathEconLibTest.VanishingRisk
