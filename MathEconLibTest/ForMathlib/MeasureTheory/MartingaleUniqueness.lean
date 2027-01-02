/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

import MathEconLib

/-!
# Public statements for martingale uniqueness and the pricing of a claim

Pin both equivalences through `import MathEconLib`. There is no bound on dates, number of
assets or support.
-/

open MeasureTheory

namespace MathEconLibTest.MartingaleUniqueness

variable {Ω J ι : Type*} {m : MeasurableSpace Ω} [Preorder ι]
    {𝓕 : Filtration ι m} {X : J → ι → Ω → ℝ} {P : Measure Ω}

example (hex : ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
    ∀ j, Martingale (X j) 𝓕 Q) :
    (∃! Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      ∀ j, Martingale (X j) 𝓕 Q) ↔
    ∀ (Q : Measure Ω) (_ : IsProbabilityMeasure Q), Q ≪ P → P ≪ Q →
      (∀ j, Martingale (X j) 𝓕 Q) → Dense (𝓕.tradingSpan X Q : Set (Lp ℝ 1 Q)) :=
  existsUnique_equivalent_martingale_iff_dense_tradingSpan hex

example (hex : ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
    ∀ j, Martingale (X j) 𝓕 Q) (f : Ω → ℝ) :
    (∃! a : ℝ, ∀ Q : Measure Ω, IsProbabilityMeasure Q → Q ≪ P → P ≪ Q →
      (∀ j, Martingale (X j) 𝓕 Q) → Integrable f Q ∧ (∫ ω, f ω ∂Q) = a) ↔
    ∀ (Q : Measure Ω) (_ : IsProbabilityMeasure Q), Q ≪ P → P ≪ Q →
      (∀ j, Martingale (X j) 𝓕 Q) →
        ∃ g ∈ closure (𝓕.tradingSpan X Q : Set (Lp ℝ 1 Q)), g =ᵐ[Q] f :=
  existsUnique_price_iff_mem_closure_tradingSpan hex f

end MathEconLibTest.MartingaleUniqueness
