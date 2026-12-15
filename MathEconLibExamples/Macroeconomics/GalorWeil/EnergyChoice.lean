/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A bounded quadratic investment choice -/

@[expose] public section
noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Energy

def reward (b k x : ℝ) := b * x - k * x ^ 2 / 2

def choose (b k : ℝ) := max 0 (min 1 (b / k))

def UnitChoice (x : ℝ) : Prop := 0 ≤ x ∧ x ≤ 1

theorem choose_feasible (b k : ℝ) : UnitChoice (choose b k) :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem choose_strict {b k x : ℝ} (hk : 0 < k) (hx : UnitChoice x)
    (hne : x ≠ choose b k) : reward b k x < reward b k (choose b k) := by
  by_cases hb : b ≤ 0
  · have hc : choose b k = 0 := by
      unfold choose
      exact max_eq_left ((min_le_right _ _).trans
        (div_nonpos_of_nonpos_of_nonneg hb hk.le))
    rw [hc] at hne ⊢
    have hxp : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hne)
    have hbx := mul_nonpos_of_nonpos_of_nonneg hb hx.1
    have hcost := mul_pos hk (sq_pos_of_pos hxp)
    unfold reward
    nlinarith
  · by_cases hbk : k ≤ b
    · have hc : choose b k = 1 := by
        have hratio : 1 ≤ b / k := (le_div_iff₀ hk).mpr (by simpa using hbk)
        simp [choose, min_eq_left hratio]
      rw [hc] at hne ⊢
      have hxl : x < 1 := lt_of_le_of_ne hx.2 hne
      have hlinear := mul_nonneg (sub_nonneg.mpr hbk) (sub_nonneg.mpr hx.2)
      have hquad := mul_pos hk (sq_pos_of_pos (sub_pos.mpr hxl))
      unfold reward
      nlinarith
    · have hbp : 0 < b := lt_of_not_ge hb
      have hbl : b < k := lt_of_not_ge hbk
      have hc : choose b k = b / k := by
        have hratio : b / k ≤ 1 := (div_le_iff₀ hk).mpr (by simpa using hbl.le)
        simp [choose, min_eq_right hratio, max_eq_right (div_pos hbp hk).le]
      rw [hc] at hne ⊢
      have hgap : reward b k (b / k) - reward b k x = k / 2 * (x - b / k) ^ 2 := by
        unfold reward
        field_simp
        ring
      have hpos := mul_pos (div_pos hk (by norm_num : (0 : ℝ) < 2))
        (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
      linarith

theorem choose_optimal {b k x : ℝ} (hk : 0 < k) (hx : UnitChoice x) :
    reward b k x ≤ reward b k (choose b k) := by
  by_cases h : x = choose b k
  · rw [h]
  · exact (choose_strict hk hx h).le

theorem choose_gt_iff {b k y : ℝ} (hk : 0 < k) (hy : 0 ≤ y) (hy1 : y < 1) :
    y < choose b k ↔ k * y < b := by
  unfold choose
  rw [lt_max_iff, lt_min_iff]
  have hzero : ¬ y < 0 := not_lt.mpr hy
  simp only [hzero, false_or, hy1, true_and]
  rw [lt_div_iff₀ hk, mul_comm]

theorem choose_mono_cost {b k l : ℝ} (hk : 0 < k) (hkl : k ≤ l) :
    choose b l ≤ choose b k := by
  have hl : 0 < l := hk.trans_le hkl
  by_cases hb : b ≤ 0
  · have hzero (c : ℝ) (hc : 0 < c) : choose b c = 0 := by
      unfold choose
      exact max_eq_left ((min_le_right _ _).trans
        (div_nonpos_of_nonpos_of_nonneg hb hc.le))
    rw [hzero k hk, hzero l hl]
  · have hratio : b / l ≤ b / k := div_le_div_of_nonneg_left (le_of_not_ge hb) hk hkl
    exact max_le_max_left _ (min_le_min_left _ hratio)

end MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Energy
end
