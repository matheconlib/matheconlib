/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.EcologyEconomy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Household choice with higher child-time costs

This extension changes both child-time cost coefficients from the original
experiment's `1/3` to `1/2`, retaining its preference weight `3/4`, subsistence
`1/2`, and human-capital technology. The common scaling preserves optimal
schooling. Fertility is a global household choice, not an imposed population
growth rate. The parameter `d` represents an AI-related schooling challenge;
its connection to AI decisions is supplied by the surrounding model.

At income at least two, fertility crosses replacement exactly at `d = 5`.
The original experiment's cheaper child costs instead keep fertility strictly
above `9/8` on this income domain, as the comparison theorem records.
-/

@[expose] public section
noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Earth

def solarFamily : Family := ⟨3 / 4, 1 / 2, 1 / 2, 1 / 2⟩

def births (z d : ℝ) : ℝ := solarFamily.fertility z (Return.E d)

def replacement (d : ℝ) : ℝ := (3 / 2 : ℝ) / (1 + Return.E d)

theorem solarFamily_admissible : solarFamily.Admissible := by
  norm_num [solarFamily, Family.Admissible]

/-- Scaling both child costs by the same factor preserves the ratio optimum. -/
theorem solarFamily_schooling {d : ℝ} (hd : 0 ≤ d) :
    solarFamily.EducationDemand (fun e => Return.H e d) (Return.E d) := by
  have ho := Experiment.optimal_school hd
  refine ⟨ho.1, ?_⟩
  intro e he
  have hi := ho.2 e he
  have hc (v a : ℝ) :
      v / Parent.childCost Experiment.economy.family.q Experiment.economy.family.u a =
        3 * (v / (1 + a)) := by
    change v / (1 / 3 + 1 / 3 * a) = _
    rw [show (1 : ℝ) / 3 + 1 / 3 * a = (1 + a) / 3 by ring, div_div_eq_mul_div]
    ring
  have hs (v a : ℝ) :
      v / Parent.childCost solarFamily.q solarFamily.u a = 2 * (v / (1 + a)) := by
    change v / (1 / 2 + 1 / 2 * a) = _
    rw [show (1 : ℝ) / 2 + 1 / 2 * a = (1 + a) / 2 by ring, div_div_eq_mul_div]
    ring
  rw [hc, hc] at hi
  rw [hs, hs]
  change 3 * (Return.H e d / (1 + e)) ≤
    3 * (Return.H (Return.E d) d / (1 + Return.E d)) at hi
  linarith

theorem family_choice {z d w : ℝ} (hz : 2 ≤ z) (hd : 0 ≤ d) (hw : 0 < w) :
    solarFamily.IsChoice z w (fun e => Return.H e d) (births z d) (Return.E d) := by
  apply Family.choice_of_ratio solarFamily_admissible
  · change (1 / 2 : ℝ) < z
    linarith
  · exact hw
  · exact fun e he => Return.hpos he hd
  · exact solarFamily_schooling hd

private theorem affordable {z : ℝ} (hz : 2 ≤ z) : (3 / 4 : ℝ) ≤ 1 - (1 / 2) / z := by
  have hz0 : 0 < z := by linarith
  have hdiv : (1 / 2 : ℝ) / z ≤ 1 / 4 := (div_le_iff₀ hz0).mpr (by linarith)
  linarith

theorem births_eq {z d : ℝ} (hz : 2 ≤ z) (_hd : 0 ≤ d) :
    births z d = replacement d := by
  unfold births
  rw [Family.fertility_of_unconstrained (show solarFamily.γ ≤ 1 - solarFamily.c / z from
    affordable hz)]
  change (3 / 4 : ℝ) / (1 / 2 + 1 / 2 * Return.E d) = (3 / 2) / (1 + Return.E d)
  rw [show (1 : ℝ) / 2 + 1 / 2 * Return.E d = (1 + Return.E d) / 2 by ring,
    div_div_eq_mul_div]
  ring

theorem replacement_low {d : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ 1) :
    replacement d = 3 / 2 := by
  simp [replacement, Return.education_corner hd0 hd]

theorem replacement_high {d : ℝ} (hd : 1 ≤ d) :
    replacement d = 3 * (d + 3) / (4 * (d + 1)) := by
  have hp : 0 ≤ (d - 1) / (d + 3) := div_nonneg (by linarith) (by linarith)
  have h3 : d + 3 ≠ 0 := ne_of_gt (by linarith)
  have h1 : d + 1 ≠ 0 := ne_of_gt (by linarith)
  have hsum : 1 + (d - 1) / (d + 3) ≠ 0 := ne_of_gt (by linarith)
  rw [replacement, Return.E, max_eq_right hp]
  field_simp
  ring

theorem replacement_pos {d : ℝ} (hd : 0 ≤ d) : 0 < replacement d := by
  have he := (Return.education_bounded hd).1
  unfold replacement
  positivity

theorem replacement_gt_iff {d : ℝ} (hd : 0 ≤ d) : 1 < replacement d ↔ d < 5 := by
  by_cases hlo : d ≤ 1
  · rw [replacement_low hd hlo]
    constructor <;> intro h <;> linarith
  · rw [replacement_high (le_of_not_ge hlo)]
    rw [lt_div_iff₀ (show 0 < 4 * (d + 1) by linarith)]
    constructor <;> intro h <;> linarith

theorem replacement_eq_iff {d : ℝ} (hd : 0 ≤ d) : replacement d = 1 ↔ d = 5 := by
  by_cases hlo : d ≤ 1
  · rw [replacement_low hd hlo]
    constructor <;> intro h <;> linarith
  · rw [replacement_high (le_of_not_ge hlo)]
    rw [div_eq_iff (show 4 * (d + 1) ≠ 0 from ne_of_gt (by linarith))]
    constructor <;> intro h <;> linarith

theorem replacement_lt_iff {d : ℝ} (hd : 0 ≤ d) : replacement d < 1 ↔ 5 < d := by
  by_cases hlo : d ≤ 1
  · rw [replacement_low hd hlo]
    constructor <;> intro h <;> linarith
  · rw [replacement_high (le_of_not_ge hlo)]
    rw [div_lt_iff₀ (show 0 < 4 * (d + 1) by linarith)]
    constructor <;> intro h <;> linarith

/-- The original experiment has child-time costs `1/3`, and does not share
the new family's below-replacement regime at income at least two. -/
theorem original_births_gt {z d : ℝ} (hz : 2 ≤ z) (hd : 0 ≤ d) :
    (9 / 8 : ℝ) < Experiment.economy.family.fertility z (Return.E d) := by
  rw [Family.fertility_of_unconstrained (show Experiment.economy.family.γ ≤
    1 - Experiment.economy.family.c / z from affordable hz)]
  change (9 / 8 : ℝ) < (3 / 4) / (1 / 3 + 1 / 3 * Return.E d)
  have he := Return.education_bounded hd
  apply (lt_div_iff₀ (show 0 < (1 / 3 : ℝ) + 1 / 3 * Return.E d by linarith)).mpr
  linarith

end MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Earth
end
