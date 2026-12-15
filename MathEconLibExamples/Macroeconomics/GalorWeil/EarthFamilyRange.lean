/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.EarthFamily
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The range of child costs admitting replacement fertility

Both child-time coefficients equal `τ > 0`, while the original preference
weight and subsistence level are retained. Common scaling of these costs
preserves the original global schooling optimum. At income at least two,
a finite schooling challenge strictly above one yields replacement fertility
exactly when `3/8 < τ < 3/4`. The challenge is `(9 - 8τ)/(8τ - 3)`.
These restrictions concern household parameters, not empirical calibration.
-/

@[expose] public section
noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Earth

def commonCostFamily (τ : ℝ) : Family := ⟨3 / 4, 1 / 2, τ, τ⟩

def commonCostBirths (τ z d : ℝ) : ℝ :=
  (commonCostFamily τ).fertility z (Return.E d)

def replacementChallenge (τ : ℝ) : ℝ := (9 - 8 * τ) / (8 * τ - 3)

theorem commonCost_admissible {τ : ℝ} (hτ : 0 < τ) :
    (commonCostFamily τ).Admissible := by
  norm_num [commonCostFamily, Family.Admissible, hτ, hτ.le]

theorem commonCost_schooling {τ d : ℝ} (hτ : 0 < τ) (hd : 0 ≤ d) :
    (commonCostFamily τ).EducationDemand (fun e => Return.H e d) (Return.E d) := by
  have ho := solarFamily_schooling hd
  refine ⟨ho.1, ?_⟩
  intro e he
  have hi := ho.2 e he
  have hs (v a : ℝ) :
      v / Parent.childCost solarFamily.q solarFamily.u a = 2 * (v / (1 + a)) := by
    change v / (1 / 2 + 1 / 2 * a) = _
    rw [show (1 : ℝ) / 2 + 1 / 2 * a = (1 + a) / 2 by ring, div_div_eq_mul_div]
    ring
  have hc (v a : ℝ) :
      v / Parent.childCost (commonCostFamily τ).q (commonCostFamily τ).u a =
        τ⁻¹ * (v / (1 + a)) := by
    change v / (τ + τ * a) = _
    rw [show τ + τ * a = τ * (1 + a) by ring]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hs, hs] at hi
  rw [hc, hc]
  exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hτ.le)

theorem commonCost_choice {τ z d w : ℝ} (hτ : 0 < τ)
    (hz : 2 ≤ z) (hd : 0 ≤ d) (hw : 0 < w) :
    (commonCostFamily τ).IsChoice z w (fun e => Return.H e d)
      (commonCostBirths τ z d) (Return.E d) := by
  apply Family.choice_of_ratio (commonCost_admissible hτ)
  · change (1 / 2 : ℝ) < z
    linarith
  · exact hw
  · exact fun e he => Return.hpos he hd
  · exact commonCost_schooling hτ hd

theorem commonCost_births_formula {τ z d : ℝ} (hz : 2 ≤ z) :
    commonCostBirths τ z d = (3 / 4) / (τ + τ * Return.E d) := by
  have hz0 : 0 < z := by linarith
  have hdiv : (1 / 2 : ℝ) / z ≤ 1 / 4 := (div_le_iff₀ hz0).mpr (by linarith)
  have ha : (commonCostFamily τ).γ ≤ 1 - (commonCostFamily τ).c / z := by
    change (3 / 4 : ℝ) ≤ 1 - (1 / 2) / z
    linarith
  exact Family.fertility_of_unconstrained ha

theorem commonCost_births_high {τ z d : ℝ} (hτ : 0 < τ)
    (hz : 2 ≤ z) (hd : 1 ≤ d) :
    commonCostBirths τ z d = 3 * (d + 3) / (8 * τ * (d + 1)) := by
  have hp : 0 ≤ (d - 1) / (d + 3) := div_nonneg (by linarith) (by linarith)
  have hτ0 : τ ≠ 0 := ne_of_gt hτ
  have h3 : d + 3 ≠ 0 := ne_of_gt (by linarith)
  have h1 : d + 1 ≠ 0 := ne_of_gt (by linarith)
  have hsum : τ + τ * ((d - 1) / (d + 3)) ≠ 0 :=
    ne_of_gt (by positivity)
  rw [commonCost_births_formula hz, Return.E, max_eq_right hp]
  field_simp
  ring

/-- An explicit finite challenge realizing replacement fertility. -/
theorem commonCost_replacementChallenge {τ z : ℝ}
    (hτlo : (3 / 8 : ℝ) < τ) (hτhi : τ < 3 / 4) (hz : 2 ≤ z) :
    1 < replacementChallenge τ ∧ commonCostBirths τ z (replacementChallenge τ) = 1 := by
  have hτ : 0 < τ := by linarith
  have hden : 0 < 8 * τ - 3 := by linarith
  have hd : 1 < replacementChallenge τ := by
    unfold replacementChallenge
    apply (lt_div_iff₀ hden).mpr
    linarith
  refine ⟨hd, ?_⟩
  rw [commonCost_births_high hτ hz hd.le]
  apply (div_eq_iff (show 8 * τ * (replacementChallenge τ + 1) ≠ 0 from
    ne_of_gt (by positivity))).mpr
  have hid : replacementChallenge τ * (8 * τ - 3) = 9 - 8 * τ := by
    exact div_mul_cancel₀ _ (ne_of_gt hden)
  nlinarith

/-- Both endpoints are excluded: the threshold must be finite and lie in the
strictly positive-schooling regime `d > 1`. -/
theorem commonCost_replacement_exists_iff {τ z : ℝ} (hτ : 0 < τ) (hz : 2 ≤ z) :
    (∃ d : ℝ, 1 < d ∧ commonCostBirths τ z d = 1) ↔
      (3 / 8 : ℝ) < τ ∧ τ < 3 / 4 := by
  constructor
  · rintro ⟨d, hd, he⟩
    rw [commonCost_births_high hτ hz hd.le] at he
    have hdp : 0 < d + 1 := by linarith
    have hid := (div_eq_iff (show 8 * τ * (d + 1) ≠ 0 from
      ne_of_gt (by positivity))).mp he
    constructor
    · by_contra hbad
      have hm := mul_le_mul_of_nonneg_right (le_of_not_gt hbad) hdp.le
      nlinarith
    · by_contra hbad
      have hm := mul_le_mul_of_nonneg_right (le_of_not_gt hbad) hdp.le
      nlinarith
  · rintro ⟨hτlo, hτhi⟩
    exact ⟨replacementChallenge τ, commonCost_replacementChallenge hτlo hτhi hz⟩

end MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Earth
end
