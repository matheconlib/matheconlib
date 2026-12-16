/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

import MathEconLibExamples.Probability.ClosureGap
import MathEconLib.ForMathlib.MeasureTheory.EquivalentLocalMartingale
import Mathlib.Probability.Distributions.Geometric

/-!
# Regression tests for common martingale laws

Check the exact topology and the unrestricted set of dates. The geometric example
also tests that equivalent probabilities for all finite horizons need not give a
common local martingale law.
-/

open Filter ProbabilityTheory MeasureTheory MathEconLib.Examples.Survival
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

example : ∃ (P : Measure ℕ) (_ : IsProbabilityMeasure P),
    (∀ T : ℝ≥0, ∃ Q : Measure ℕ, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
        Martingale (fun t ↦ clockPrice P (min t T)) clockHistory Q) ∧
    (¬∃ Q : Measure ℕ, IsProbabilityMeasure Q ∧
      Locally (fun Y ↦ Martingale Y clockHistory Q) clockHistory (clockPrice P) Q) ∧
    (∀ f : Lp ℝ ∞ P, 0 ≤ f → f ∈ closure {x | ∃ g ∈ gains P, x ≤ g} → f = 0) ∧
    Lp.const ∞ P (1 / 2 : ℝ) ∈ Lp.weakStarClosure (gains P : Set (Lp ℝ ∞ P)) ∧
    ¬∀ f : Lp ℝ ∞ P, 0 ≤ f → f ∈ Lp.weakStarClosure
      {x | ∃ g ∈ gains P, x ≤ g} → f = 0 := by
  let p : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  have h₀ : p ≠ 0 := by
    intro h
    have : (1 / 2 : ℝ) = 0 := congrArg Subtype.val h
    norm_num at this
  have h₁ : p ≠ 1 := by
    intro h
    have : (1 / 2 : ℝ) = 1 := congrArg Subtype.val h
    norm_num at this
  let P := geometricMeasure p
  have hp (n : ℕ) : P {n} ≠ 0 := by
    rw [show P = geometricMeasure p from rfl, geometricMeasure_singleton h₀]
    exact (ENNReal.ofReal_pos.mpr (geometricMeasure_pos h₀ h₁ n)).ne'
  refine ⟨P, inferInstance, exists_clock_law P hp, ?_, eq_zero_of_mem_normClosure P hp,
    half_mem_weakStarClosure P, fails_weakStar_test P⟩
  rintro ⟨Q, hQ, hl⟩
  exact no_common_local_law P Q hl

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

/- An observable positive drift over a real interval is incompatible with even a
local martingale law. No integrability of the drift is required. -/
example {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {b : Ω → ℝ} (hb : ∀ᵐ ω ∂P, 0 < b ω) :
    ¬Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ (t : ℝ) * b ω) P := by
  rintro ⟨σ, hσ, hm⟩
  let Z n := stoppedProcess (fun t : ℝ≥0 ↦ {ω | ⊥ < σ n ω}.indicator
    (fun ω ↦ (t : ℝ) * b ω)) (σ n)
  have hz (n) : Z n 1 =ᵐ[P] 0 := by
    have he : Z n 0 = 0 := by
      ext ω
      unfold Z
      rw [stoppedProcess_eq_of_le (show (↑(0 : ℝ≥0) : WithTop ℝ≥0) ≤ σ n ω from bot_le)]
      simp
    have hi : ∫ ω, Z n 1 ω ∂P = 0 := by
      have he' : ∫ ω, Z n 0 ω ∂P = ∫ ω, Z n 1 ω ∂P := by
        simpa only [setIntegral_univ] using (hm n).setIntegral_eq
          (show (0 : ℝ≥0) ≤ 1 by simp) MeasurableSet.univ
      rw [← he', he]
      simp
    refine (integral_eq_zero_iff_of_nonneg_ae ?_ ((hm n).integrable 1)).mp hi
    filter_upwards [hb] with ω hω
    change (0 : ℝ) ≤ _
    unfold stoppedProcess
    dsimp only
    by_cases h : ω ∈ {ω | ⊥ < σ n ω}
    · rw [Set.indicator_of_mem h]
      exact mul_nonneg (NNReal.coe_nonneg _) hω.le
    · exact le_of_eq (Set.indicator_of_notMem h _).symm
  have hf : ∀ᵐ _ ∂P, False := by
    filter_upwards [hb, hσ.tendsto_top, ae_all_iff.mpr hz] with ω hω ht he
    obtain ⟨n, hn⟩ := (ht.eventually (Ioi_mem_nhds (WithTop.coe_lt_top (1 : ℝ≥0)))).exists
    change (↑(1 : ℝ≥0) : WithTop ℝ≥0) < σ n ω at hn
    have h := he n
    change Z n 1 ω = 0 at h
    unfold Z at h
    rw [stoppedProcess_eq_of_le hn.le, Set.indicator_of_mem
      (s := {ω | ⊥ < σ n ω}) (bot_le.trans_lt hn), NNReal.coe_one, one_mul] at h
    exact hω.ne' h
  exact hf.exists.choose_spec

end MathEconLibTest.KrepsYan
