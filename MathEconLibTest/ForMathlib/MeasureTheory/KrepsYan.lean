/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

import MathEconLib

/-!
# Public statements for common martingale laws

Pin the two weak-star criteria through `import MathEconLib`: a common martingale law for prices
bounded at each date, and a common local martingale law for continuous prices.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace MathEconLibTest.KrepsYan

example {Ω J ι : Type*} {m : MeasurableSpace Ω} [Preorder ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ι m} {S : J → ι → Ω → ℝ}
    (ha : ∀ j, StronglyAdapted 𝓕 (S j))
    (hb : ∀ j t, ∃ C : ℝ, ∀ᵐ ω ∂P, ‖S j t ω‖ ≤ C) :
    (∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧ ∀ j, Martingale (S j) 𝓕 Q) ↔
    ∀ f : Lp ℝ ∞ P, 0 ≤ f → f ∈ Lp.weakStarClosure
      {x | ∃ g ∈ Submodule.span ℝ (𝓕.elementaryIncrements S P), x ≤ g} → f = 0 :=
  exists_equivalent_martingale_iff_weakStarClosure ha hb

/- Pin the continuous time theorem with possibly infinitely many assets. No essential
bound, moment hypothesis, or choice of a localizing sequence is supplied. -/
example {Ω J : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {X : J → ℝ≥0 → Ω → ℝ}
    (ha : ∀ j, StronglyAdapted 𝓕 (X j)) (hc : ∀ j ω, Continuous (fun t ↦ X j t ω)) :
    (∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      ∀ j, Locally (fun Y ↦ Martingale Y 𝓕 Q) 𝓕 (X j) Q) ↔
    let σ := fun j (n : ℕ) ↦ hittingAfter (X j) {x | n ≤ ‖x‖} ⊥
    let Z := fun k : J × ℕ ↦ stoppedProcess
      (fun u ↦ {ω | ⊥ < σ k.1 k.2 ω}.indicator (X k.1 u)) (σ k.1 k.2)
    ∀ f : Lp ℝ ∞ P, 0 ≤ f → f ∈ Lp.weakStarClosure
      {x | ∃ g ∈ Submodule.span ℝ (𝓕.elementaryIncrements Z P), x ≤ g} → f = 0 :=
  exists_equivalent_local_martingale_iff_continuous_weakStarClosure (P := P) ha hc

end MathEconLibTest.KrepsYan
