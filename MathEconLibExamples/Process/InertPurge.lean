/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Minimum purge with inert material in the fresh feed

Product contains no inert material. The only external discharge besides product
is purge. The separator can attain any purge assay from zero to the supplied
ceiling. In applications the fresh assay and ceiling are fractions in [0,1].
This is an aggregate balance model, with no kinetics or equipment constraints.
-/

@[expose] public section

namespace MathEconLibExamples.InertPurge

/-- Some fresh flow and purge assay satisfy both plant boundary balances. -/
def admissible (product feed ceiling waste : ℝ) : Prop :=
  0 ≤ waste ∧ ∃ fresh assay : ℝ, 0 ≤ fresh ∧ 0 ≤ assay ∧ assay ≤ ceiling ∧
    fresh = product + waste ∧ assay * waste = feed * fresh

variable {P a b w : ℝ}

/-- The minimum is attained even when the inert load is zero. -/
theorem admissible_iff (hP : 0 ≤ P) (ha : 0 ≤ a) (hab : a < b) :
    admissible P a b w ↔ a * P / (b - a) ≤ w := by
  rw [div_le_iff₀ (sub_pos.mpr hab)]
  constructor
  · rintro ⟨hw, f, c, _, _, hc, rfl, he⟩
    nlinarith [mul_le_mul_of_nonneg_right hc hw]
  · intro h
    have hw := nonneg_of_mul_nonneg_left ((mul_nonneg ha hP).trans h) (sub_pos.mpr hab)
    have hf := add_nonneg hP hw
    have hu : a * (P + w) ≤ b * w := by nlinarith
    rcases hw.eq_or_lt with he | he
    · subst w
      refine ⟨le_rfl, P + 0, 0, hf, le_rfl, ha.trans hab.le, rfl, ?_⟩
      nlinarith [mul_nonneg ha hP]
    · exact ⟨hw, P + w, a * (P + w) / w, hf, div_nonneg (mul_nonneg ha hf) hw,
        (div_le_iff₀ he).mpr hu, rfl, div_mul_cancel₀ _ he.ne'⟩

/-- A positive inert load forces the purge to be enriched relative to fresh feed. -/
theorem enrichment_needed (h : admissible P a b w) (hload : 0 < a * P) : a < b := by
  obtain ⟨hw, f, c, _, _, hc, rfl, he⟩ := h
  by_contra! hn
  nlinarith [mul_le_mul_of_nonneg_right (hc.trans hn) hw]

/-- A tail stream of size T can sustain the operation exactly above the floor. -/
theorem feasible_iff (hP : 0 ≤ P) (ha : 0 ≤ a) (hab : a < b) (T : ℝ) :
    (∃ w, admissible P a b w ∧ w ≤ T) ↔ a * P / (b - a) ≤ T := by
  simp_rw [admissible_iff hP ha hab]
  exact ⟨fun ⟨_, h, k⟩ ↦ h.trans k, fun h ↦ ⟨T, h, le_rfl⟩⟩

/-- Product 8 with a 10% feed and 50% ceiling needs two units of purge. -/
example : admissible 8 0.1 0.5 w ↔ 2 ≤ w := by
  rw [admissible_iff (by norm_num) (by norm_num) (by norm_num)]
  norm_num

end MathEconLibExamples.InertPurge
