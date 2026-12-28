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

The geometric example checks the topology and the unrestricted set of dates. Equivalent
probabilities for all finite horizons need not give a common local martingale law. An observable
positive drift excludes a local martingale law. A path that starts outside the exit ball is
stopped at zero.
-/

open Filter ProbabilityTheory MeasureTheory MathEconLib.Examples.Survival
open scoped ENNReal NNReal

namespace MathEconLibTest.KrepsYanExamples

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

/- The initial price is above the exit radius. The exit is immediate and, with the time-zero
indicator in `Locally`, the stopped path is zero at every date although the price is not. -/
example {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {n : ℕ} {ω : Ω} (h : (n : ℝ) < ‖X 0 ω‖) :
    let σ := hittingAfter X {x | (n : ℝ) ≤ ‖x‖} ⊥
    X 0 ω ≠ 0 ∧
      ∀ t, stoppedProcess (fun u ↦ {ω | ⊥ < σ ω}.indicator (X u)) σ t ω = 0 := by
  intro σ
  refine ⟨norm_pos_iff.mp ((Nat.cast_nonneg n).trans_lt h), fun t ↦ ?_⟩
  exact Set.indicator_of_notMem
    (fun hσ : ⊥ < σ ω ↦ hσ.not_ge (hittingAfter_le_of_mem bot_le h.le)) _

end MathEconLibTest.KrepsYanExamples
