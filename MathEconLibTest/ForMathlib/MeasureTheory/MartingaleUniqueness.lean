/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

import MathEconLibExamples.Probability.RareClaimDensity

/-!
# Tests for martingale uniqueness and the pricing of a claim

No bound on dates, number of assets or support. Test both directions of the
price and density statements and the example with a half-open price interval.
-/

open MeasureTheory Set MathEconLib.Examples.RareClaims

namespace MathEconLibTest.MartingaleUniqueness

section General

variable {Ω J ι : Type*} {m : MeasurableSpace Ω} [Preorder ι]
    {𝓕 : Filtration ι m} {X : J → ι → Ω → ℝ} {P : Measure Ω}

example (hu : ∃! Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
    ∀ j, Martingale (X j) 𝓕 Q) (Q : Measure Ω) [IsProbabilityMeasure Q]
    (hq : Q ≪ P) (hp : P ≪ Q) (hm : ∀ j, Martingale (X j) 𝓕 Q) :
    Dense (𝓕.tradingSpan X Q : Set (Lp ℝ 1 Q)) :=
  (existsUnique_equivalent_martingale_iff_dense_tradingSpan hu.exists).mp hu Q
    inferInstance hq hp hm

example (hex : ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
    ∀ j, Martingale (X j) 𝓕 Q)
    (hd : ∀ (Q : Measure Ω) (_ : IsProbabilityMeasure Q), Q ≪ P → P ≪ Q →
      (∀ j, Martingale (X j) 𝓕 Q) → Dense (𝓕.tradingSpan X Q : Set (Lp ℝ 1 Q))) :
    ∃! Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      ∀ j, Martingale (X j) 𝓕 Q :=
  (existsUnique_equivalent_martingale_iff_dense_tradingSpan hex).mpr hd

example (hex : ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
    ∀ j, Martingale (X j) 𝓕 Q) (f : Ω → ℝ) :
    (∃! a : ℝ, ∀ Q : Measure Ω, IsProbabilityMeasure Q → Q ≪ P → P ≪ Q →
      (∀ j, Martingale (X j) 𝓕 Q) → Integrable f Q ∧ (∫ ω, f ω ∂Q) = a) ↔
    ∀ (Q : Measure Ω) (_ : IsProbabilityMeasure Q), Q ≪ P → P ≪ Q →
      (∀ j, Martingale (X j) 𝓕 Q) →
        ∃ g ∈ closure (𝓕.tradingSpan X Q : Set (Lp ℝ 1 Q)), g =ᵐ[Q] f :=
  existsUnique_price_iff_mem_closure_tradingSpan hex f

end General

example : Dense (information.tradingSpan asset law : Set (Lp ℝ 1 law)) ∧
    ¬∃! M : Measure ℕ, IsProbabilityMeasure M ∧ M ≪ law ∧ law ≪ M ∧
       ∀ n, Martingale (asset n) information M :=
  ⟨dense_law, nonunique⟩

example : {a : ℝ | ∃ M : Measure ℕ, IsProbabilityMeasure M ∧ M ≪ law ∧ law ≪ M ∧
    (∀ n, Martingale (asset n) information M) ∧ M.real {0} = a} = Ioc 0 (1 / 2) :=
  prices

example : ∃ M : Measure ℕ, ∃ _ : IsProbabilityMeasure M, M ≪ law ∧ law ≪ M ∧
    (∀ n, Martingale (asset n) information M) ∧ M.real {0} = 1 / 4 ∧
    ¬Dense (information.tradingSpan asset M : Set (Lp ℝ 1 M)) := by
  have hp : (1 / 4 : ℝ) ∈ Ioc 0 (1 / 2) := by constructor <;> norm_num
  rw [← prices] at hp
  obtain ⟨M, hM, h₁, h₂, hm, he⟩ := hp
  refine ⟨M, hM, h₁, h₂, hm, he, fun hd ↦ ?_⟩
  rw [(dense_iff_eq_law h₂ hm).mp hd, law_zero] at he
  norm_num at he

end MathEconLibTest.MartingaleUniqueness
