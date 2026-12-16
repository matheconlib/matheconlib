/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

import MathEconLibExamples.Probability.RareClaimIssue
import MathEconLibExamples.Probability.ClosureGap
import Mathlib.Tactic.NormNum

/-!
# Tests for local martingale laws and bounded claims

Check continuous paths on the whole nonnegative time axis. The two countable
markets distinguish norm from Fatou closure, and the existence of an issue
price from an upper bound on valuations.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace MathEconLibTest.LocalMartingaleUniqueness

section Continuous

variable {Ω J : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {X : J → ℝ≥0 → Ω → ℝ}

example (ha : ∀ j, StronglyAdapted 𝓕 (X j)) (hc : ∀ j ω, Continuous (fun t ↦ X j t ω)) :
    (∃! Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      ∀ j, Locally (fun Y ↦ Martingale Y 𝓕 Q) 𝓕 (X j) Q) ↔
    let σ := fun j (n : ℕ) ↦ hittingAfter (X j) {x | n ≤ ‖x‖} ⊥
    let Z := stoppedFamily X σ
    (∀ f : Lp ℝ ∞ P, 0 ≤ f → Lp.FatouClosure
      {x | ∃ g ∈ Submodule.span ℝ (𝓕.elementaryIncrements Z P), x ≤ g} f → f = 0) ∧
    ∀ (Q : Measure Ω) (_ : IsProbabilityMeasure Q), Q ≪ P → P ≪ Q →
      (∀ j, Locally (fun Y ↦ Martingale Y 𝓕 Q) 𝓕 (X j) Q) →
        Dense (𝓕.tradingSpan Z Q : Set (Lp ℝ 1 Q)) := by
  simp_rw [Lp.fatouClosure_lower_iff]
  exact existsUnique_equivalent_local_martingale_iff_continuous ha hc

end Continuous

section Survival

open MathEconLib.Examples.Survival

example (P : Measure ℕ) [IsProbabilityMeasure P] (hp : ∀ n, P {n} ≠ 0) :
    (∀ f : Lp ℝ ∞ P, 0 ≤ f → f ∈ closure {x | ∃ g ∈ gains P, x ≤ g} → f = 0) ∧
    Lp.FatouClosure {x | ∃ g ∈ gains P, x ≤ g} (Lp.const ∞ P (1 / 2 : ℝ)) := by
  refine ⟨eq_zero_of_mem_normClosure P hp, (Lp.fatouClosure_lower_iff _ _).mpr ?_⟩
  let C : Set (WeakBilin (Lp.integralPairing P)) := (gains P : Set (Lp ℝ ∞ P))
  let D : Set (WeakBilin (Lp.integralPairing P)) := {x : Lp ℝ ∞ P | ∃ g ∈ gains P, x ≤ g}
  have h : C ⊆ D := fun g hg ↦ ⟨g, hg, le_rfl⟩
  exact closure_mono h (half_mem_weakStarClosure P)

end Survival

section Claim

open MathEconLib.Examples.RareClaims

example :
    let passes (a : ℝ) := ∀ x : Lp ℝ ∞ law, 0 ≤ x → Lp.FatouClosure
      {y | ∃ g ∈ Submodule.span ℝ (insert (claim - Lp.const ∞ law a)
        (information.elementaryIncrements asset law)), y ≤ g} x → x = 0
    ¬ passes 0 ∧ passes (1 / 2) ∧ ¬ passes 1 ∧
      ∀ a ∈ Ioo (0 : ℝ) (1 / 2), passes a ∧
        ¬ Lp.FatouClosure {y | ∃ g ∈ Submodule.span ℝ
          (information.elementaryIncrements asset law), y ≤ g} (claim - Lp.const ∞ law a) := by
  intro passes
  have h (a : ℝ) : passes a ↔ a ∈ Ioc (0 : ℝ) (1 / 2) := by
    rw [← issue_prices]
    rfl
  refine ⟨by norm_num [h], by norm_num [h], by norm_num [h], ?_⟩
  intro a ha
  exact ⟨(h a).mpr ⟨ha.1, ha.2.le⟩, mt (cover_iff a).mp (not_le.mpr ha.2)⟩

end Claim

end MathEconLibTest.LocalMartingaleUniqueness
