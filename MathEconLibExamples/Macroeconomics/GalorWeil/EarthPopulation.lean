/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.EarthFamily
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A population path with a stable endogenous replacement level

The normalized population k*N determines the household replacement rate.
Every positive path stays between its initial population and 5/k. A uniform
contraction of the distance from this fixed point proves convergence without
assuming a future population ceiling or imposing replacement fertility.
-/

@[expose] public section
noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Earth

def people (k N₀ : ℝ) : ℕ → ℝ
  | 0 => N₀
  | t + 1 => people k N₀ t * replacement (k * people k N₀ t)

theorem people_initial (k N₀ : ℝ) : people k N₀ 0 = N₀ := rfl

theorem people_succ (k N₀ : ℝ) (t : ℕ) :
    people k N₀ (t + 1) = people k N₀ t * replacement (k * people k N₀ t) := rfl

theorem people_pos {k N₀ : ℝ} (hk : 0 < k) (hN : 0 < N₀) (t : ℕ) :
    0 < people k N₀ t := by
  induction t with
  | zero => exact hN
  | succ t ih => exact mul_pos ih (replacement_pos (mul_pos hk ih).le)

theorem replacement_deviation {d : ℝ} (hd : 1 ≤ d) :
    d * replacement d - 5 = (d - 5) * ((3 * d + 4) / (4 * (d + 1))) := by
  rw [replacement_high hd]
  have hden : 4 * (d + 1) ≠ 0 := by positivity
  field_simp
  ring

private theorem deviation_ratio {d : ℝ} (hd : 1 ≤ d) :
    0 ≤ (3 * d + 4) / (4 * (d + 1)) ∧ (3 * d + 4) / (4 * (d + 1)) ≤ 7 / 8 := by
  have hden : 0 < 4 * (d + 1) := by positivity
  constructor
  · positivity
  · apply (div_le_iff₀ hden).mpr
    nlinarith

theorem replacement_step_between {d : ℝ} (hd : 0 ≤ d) :
    min d 5 ≤ d * replacement d ∧ d * replacement d ≤ max d 5 := by
  by_cases hlow : d ≤ 1
  · rw [replacement_low hd hlow, min_eq_left (by linarith : d ≤ 5),
      max_eq_right (by linarith : d ≤ 5)]
    constructor <;> nlinarith
  · have hhigh : 1 ≤ d := (lt_of_not_ge hlow).le
    obtain ⟨hr0, hr⟩ := deviation_ratio hhigh
    have heq := replacement_deviation hhigh
    have hr1 : (3 * d + 4) / (4 * (d + 1)) ≤ 1 := by linarith
    by_cases hfive : d ≤ 5
    · rw [min_eq_left hfive, max_eq_right hfive]
      have hp := mul_nonneg (sub_nonneg.mpr hfive) (sub_nonneg.mpr hr1)
      have hq := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hfive) hr0
      constructor <;> nlinarith
    · have hfive' : 5 ≤ d := (lt_of_not_ge hfive).le
      rw [min_eq_right hfive', max_eq_left hfive']
      have hp := mul_nonneg (sub_nonneg.mpr hfive') (sub_nonneg.mpr hr1)
      have hq := mul_nonneg (sub_nonneg.mpr hfive') hr0
      constructor <;> nlinarith

private theorem population_step_between {k N : ℝ} (hk : 0 < k) (hN : 0 < N) :
    min N (5 / k) ≤ N * replacement (k * N) ∧
      N * replacement (k * N) ≤ max N (5 / k) := by
  have hb := replacement_step_between (mul_pos hk hN).le
  by_cases h : N ≤ 5 / k
  · have hd : k * N ≤ 5 := by
      simpa [mul_comm] using (le_div_iff₀ hk).mp h
    rw [min_eq_left hd, max_eq_right hd] at hb
    rw [min_eq_left h, max_eq_right h]
    constructor
    · nlinarith [hb.1]
    · apply (le_div_iff₀ hk).mpr
      nlinarith [hb.2]
  · have h' : 5 / k ≤ N := (lt_of_not_ge h).le
    have hd : 5 ≤ k * N := by
      simpa [mul_comm] using (div_le_iff₀ hk).mp h'
    rw [min_eq_right hd, max_eq_left hd] at hb
    rw [min_eq_right h', max_eq_left h']
    constructor
    · apply (div_le_iff₀ hk).mpr
      nlinarith [hb.1]
    · nlinarith [hb.2]

theorem people_bounds {k N₀ : ℝ} (hk : 0 < k) (hN : 0 < N₀) (t : ℕ) :
    min N₀ (5 / k) ≤ people k N₀ t ∧ people k N₀ t ≤ max N₀ (5 / k) := by
  induction t with
  | zero => exact ⟨min_le_left _ _, le_max_left _ _⟩
  | succ t ih =>
    have hb := population_step_between hk (people_pos hk hN t)
    rw [people_succ]
    exact ⟨(le_min ih.1 (min_le_right _ _)).trans hb.1,
      hb.2.trans (max_le ih.2 (le_max_right _ _))⟩

theorem replacement_step_contract {m d : ℝ}
    (hm : 0 < m) (hm1 : m ≤ 1) (hmd : m ≤ d) :
    |d * replacement d - 5| ≤ (1 - m / 10) * |d - 5| := by
  have hd : 0 ≤ d := hm.le.trans hmd
  by_cases hlow : d ≤ 1
  · rw [replacement_low hd hlow]
    rw [abs_of_nonpos (by nlinarith : d * (3 / 2 : ℝ) - 5 ≤ 0),
      abs_of_nonpos (by linarith : d - 5 ≤ 0)]
    nlinarith [mul_nonneg hm.le hd]
  · have hhigh : 1 ≤ d := (lt_of_not_ge hlow).le
    obtain ⟨hr0, hr⟩ := deviation_ratio hhigh
    rw [replacement_deviation hhigh, abs_mul, abs_of_nonneg hr0]
    have hratio : (3 * d + 4) / (4 * (d + 1)) ≤ 1 - m / 10 := by linarith
    calc
      _ ≤ |d - 5| * (1 - m / 10) := mul_le_mul_of_nonneg_left hratio (abs_nonneg _)
      _ = _ := mul_comm _ _

theorem people_error_bound {k N₀ : ℝ} (hk : 0 < k) (hN : 0 < N₀) (t : ℕ) :
    |k * people k N₀ t - 5| ≤
      (1 - min (k * N₀) 1 / 10) ^ t * |k * N₀ - 5| := by
  let m := min (k * N₀) 1
  have hm : 0 < m := lt_min (mul_pos hk hN) zero_lt_one
  have hm1 : m ≤ 1 := min_le_right _ _
  have hq : 0 ≤ 1 - m / 10 := by linarith
  change _ ≤ (1 - m / 10) ^ t * _
  have hfloor (t : ℕ) : m ≤ k * people k N₀ t := by
    have hmN : m ≤ k * N₀ := min_le_left _ _
    have hm5 : m ≤ 5 := by linarith
    have hlo : m / k ≤ min N₀ (5 / k) := by
      apply le_min
      · apply (div_le_iff₀ hk).mpr
        simpa [mul_comm] using hmN
      · exact (div_le_div_iff_of_pos_right hk).mpr hm5
    have hh := hlo.trans (people_bounds hk hN t).1
    simpa [mul_comm] using (div_le_iff₀ hk).mp hh
  induction t with
  | zero => simp [people_initial]
  | succ t ih =>
    have hs := replacement_step_contract hm hm1 (hfloor t)
    rw [people_succ]
    calc
      |k * (people k N₀ t * replacement (k * people k N₀ t)) - 5|
          = |(k * people k N₀ t) * replacement (k * people k N₀ t) - 5| := by ring_nf
      _ ≤ (1 - m / 10) * |k * people k N₀ t - 5| := hs
      _ ≤ (1 - m / 10) * ((1 - m / 10) ^ t * |k * N₀ - 5|) :=
        mul_le_mul_of_nonneg_left ih hq
      _ = (1 - m / 10) ^ (t + 1) * |k * N₀ - 5| := by rw [pow_succ]; ring

theorem people_tendsto {k N₀ : ℝ} (hk : 0 < k) (hN : 0 < N₀) :
    Filter.Tendsto (people k N₀) Filter.atTop (nhds (5 / k)) := by
  let m := min (k * N₀) 1
  have hm : 0 < m := lt_min (mul_pos hk hN) zero_lt_one
  have hm1 : m ≤ 1 := min_le_right _ _
  have hq0 : 0 ≤ 1 - m / 10 := by linarith
  have hq1 : 1 - m / 10 < 1 := by linarith
  have hgeom : Filter.Tendsto (fun t : ℕ => (1 - m / 10) ^ t * |k * N₀ - 5|)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const |k * N₀ - 5|
  have herr : Filter.Tendsto (fun t => |k * people k N₀ t - 5|) Filter.atTop (nhds 0) :=
    squeeze_zero (fun t => abs_nonneg _) (people_error_bound hk hN) hgeom
  have hnorm : Filter.Tendsto (fun t => k * people k N₀ t) Filter.atTop (nhds 5) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [Real.norm_eq_abs] using herr
  have hdiv := hnorm.div_const k
  simpa [ne_of_gt hk] using hdiv

end MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Earth
end
