/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Choice.Maximizers
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coordination and the Coasean firm-size ceiling

Imas, Koh and Legg, *Organizing Intelligence* (2026), §§3 and 5.1,
https://arxiv.org/abs/2611.05417. Maximize average product in their CES
example at fixed composition. At zero use the continuous extension, so
a zero preferred size represents the atomistic limit. Eligibility for a
finite workforce is separate from technological returns. No equilibrium
selection or concentration conclusion is assumed or derived.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.CoaseanCeiling

open MathEconLib.Choice MathEconLib.Preferences Set Real

variable {L φ z x y B : ℝ}

/-- L is competence, φ the scale gain, z mean coordination, and m mass. -/
def product (L φ z m : ℝ) : ℝ :=
  L * ((1 + m) ^ (z - 1) * exp (φ * m / (1 + m)))

/-- All optimal masses on the given feasible set. -/
def preferred (L φ z : ℝ) (S : Set ℝ) : Set ℝ :=
  maximizers (Preference.ofUtility (product L φ z)) S

/-- Unconstrained preferred mass in the subcritical regime. -/
def peak (φ z : ℝ) : ℝ := max 0 (φ / (1 - z) - 1)

private theorem compare_product (hL : 0 < L) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    product L φ z x < product L φ z y ↔
      (1 - z) * (log (1 + y) - log (1 + x)) <
        φ * y / (1 + y) - φ * x / (1 + x) := by
  have X : 0 < 1 + x := by linarith
  have Y : 0 < 1 + y := by linarith
  rw [product, product, mul_lt_mul_iff_right₀ hL, rpow_def_of_pos X, rpow_def_of_pos Y,
    ← exp_add, ← exp_add, exp_lt_exp]
  constructor <;> intro h <;> linarith

/-- A strict tangent inequality for log certifies either side of the peak. -/
theorem beats (hL : 0 < L) (hz : z < 1) (hx : 0 ≤ x) (hy : 0 ≤ y) (hne : x ≠ y)
    (h : 0 ≤ (y - x) * (φ - (1 - z) * (1 + y))) :
    product L φ z x < product L φ z y := by
  have X : 0 < 1 + x := by linarith
  have Y : 0 < 1 + y := by linarith
  have hratio : (1 + y) / (1 + x) ≠ 1 := by
    intro he
    have := (div_eq_iff X.ne').mp he
    apply hne
    linarith
  have ht := log_lt_sub_one_of_pos (div_pos Y X) hratio
  rw [log_div Y.ne' X.ne'] at ht
  apply (compare_product hL hx hy).mpr
  refine (mul_lt_mul_of_pos_left ht (sub_pos.mpr hz)).trans_le ?_
  field_simp
  linarith

/-- Even at z = 1 the scale gain makes every finite mass improvable. -/
theorem increasing (hL : 0 < L) (hφ : 0 < φ) (hz : 1 ≤ z) :
    StrictMonoOn (product L φ z) (Ici 0) := by
  intro a ha b _ hab
  change 0 ≤ a at ha
  have A : 0 < 1 + a := by linarith
  have B' : 0 < 1 + b := by linarith
  apply (compare_product hL ha (ha.trans hab.le)).mpr
  refine lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz)
    (sub_nonneg.mpr (log_lt_log A (show 1 + a < 1 + b by linarith)).le)) (sub_pos.mpr ?_)
  rw [div_lt_div_iff₀ A B']
  linarith [mul_lt_mul_of_pos_left hab hφ]

private theorem unique {S : Set ℝ} (hy : y ∈ S)
    (h : ∀ a ∈ S, a ≠ y → product L φ z a < product L φ z y) :
    preferred L φ z S = {y} := by
  ext a
  constructor
  · intro ha
    exact show a = y from by
      by_contra hn
      exact (h a ha.1 hn).not_ge (ha.2 hy)
  · intro he
    have hay : a = y := he
    subst y
    refine ⟨hy, fun b hb ↦ ?_⟩
    change product L φ z b ≤ product L φ z a
    rcases eq_or_ne b a with rfl | hn
    · exact le_rfl
    exact (h b hb hn).le

private theorem at_peak (hz : z < 1) (hx : 0 ≤ x) :
    0 ≤ (peak φ z - x) * (φ - (1 - z) * (1 + peak φ z)) := by
  unfold peak
  rcases le_total (φ / (1 - z) - 1) 0 with h | h
  · rw [max_eq_left h]
    have he := (div_le_iff₀ (sub_pos.mpr hz)).mp
      (show φ / (1 - z) ≤ 1 by linarith)
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · rw [max_eq_right h]
    have he := mul_div_cancel₀ φ (sub_pos.mpr hz).ne'
    have hh : φ - (1 - z) * (1 + (φ / (1 - z) - 1)) = 0 := by linarith
    rw [hh, mul_zero]

theorem subcritical (hL : 0 < L) (hz : z < 1) :
    preferred L φ z (Ici 0) = {peak φ z} := by
  have hp : 0 ≤ peak φ z := le_max_left _ _
  exact unique (S := Ici 0) hp fun _ hx hn ↦ beats hL hz hx hp hn (at_peak hz hx)

/-- An exact criterion for loss of a finite preferred size. -/
theorem no_ceiling_iff (hL : 0 < L) (hφ : 0 < φ) :
    preferred L φ z (Ici 0) = ∅ ↔ 1 ≤ z := by
  constructor
  · intro h
    apply le_of_not_gt
    intro hz
    rw [subcritical hL hz] at h
    exact Set.singleton_ne_empty _ h
  · intro hz
    apply Set.eq_empty_of_forall_notMem
    intro a ha
    have ha' : 0 ≤ a := ha.1
    have hb : a + 1 ∈ Ici (0 : ℝ) := show 0 ≤ a + 1 by linarith
    exact (increasing hL hφ hz ha.1 hb (by linarith)).not_ge (ha.2 hb)

/-- With a finite staffing cap, truncate the preferred size below the
threshold and exhaust the available workforce at or above it. -/
theorem capped (hL : 0 < L) (hφ : 0 < φ) (hB : 0 ≤ B) :
    preferred L φ z (Icc 0 B) = {if z < 1 then min B (peak φ z) else B} := by
  split
  next hz =>
    rcases le_total (peak φ z) B with h | h
    · rw [min_eq_right h]
      have hp : 0 ≤ peak φ z := le_max_left _ _
      exact unique ⟨hp, h⟩ fun _ hx hn ↦ beats hL hz hx.1 hp hn (at_peak hz hx.1)
    rw [min_eq_left h]
    refine unique ⟨hB, le_rfl⟩ fun a ha hn ↦ beats hL hz ha.1 hB hn ?_
    have hab : a < B := lt_of_le_of_ne ha.2 hn
    have hb : 0 < B := ha.1.trans_lt hab
    have hle := (le_max_iff.mp h).resolve_left hb.not_ge
    have hh := (le_div_iff₀ (sub_pos.mpr hz)).mp
      (show 1 + B ≤ φ / (1 - z) by linarith)
    exact mul_nonneg (sub_nonneg.mpr hab.le) (by linarith)
  next hz =>
    exact unique ⟨hB, le_rfl⟩ fun _ ha hn ↦ increasing hL hφ (le_of_not_gt hz)
      ha.1 hB (lt_of_le_of_ne ha.2 hn)

/-- At the critical boundary there is no finite optimizer, even though
average product stays strictly below a finite bound. -/
theorem critical_bound (hL : 0 < L) (hφ : 0 < φ) (hx : 0 ≤ x) :
    product L φ 1 x < L * exp φ := by
  have X : 0 < 1 + x := by linarith
  rw [product, sub_self, Real.rpow_zero, one_mul, mul_lt_mul_iff_right₀ hL,
    exp_lt_exp, div_lt_iff₀ X]
  linarith

/-- Human fraction s, human coordination h and machine coordination q.
The technological ceiling disappears exactly at this machine threshold. -/
theorem machine_threshold (hL : 0 < L) (hφ : 0 < φ) {s : ℝ} (hs : s < 1) (h q : ℝ) :
    preferred L φ (s * h + (1 - s) * q) (Ici 0) = ∅ ↔
      (1 - s * h) / (1 - s) ≤ q := by
  rw [no_ceiling_iff hL hφ, div_le_iff₀ (sub_pos.mpr hs)]
  constructor <;> intro he <;> linarith

/-- H units of scarce human labor at fixed human fraction s. -/
def feasible (H s : ℝ) : Set ℝ := {m | 0 ≤ m ∧ m * s ≤ H}

theorem staffing {H s : ℝ} (hL : 0 < L) (hφ : 0 < φ) (hH : 0 ≤ H) (hs : 0 < s) :
    preferred L φ z (feasible H s) =
      {if z < 1 then min (H / s) (peak φ z) else H / s} := by
  have he : feasible H s = Icc 0 (H / s) := by
    ext m
    exact and_congr_right fun _ ↦ (le_div_iff₀ hs).symm
  rw [he, capped hL hφ (div_nonneg hH hs.le)]

/-- With finite human supply, only the machine-only mix can lose both
the staffing constraint and the technological ceiling. -/
theorem unconstrained_iff {H s : ℝ} (hL : 0 < L) (hφ : 0 < φ) (hH : 0 ≤ H)
    (hs : 0 ≤ s) (h q : ℝ) :
    preferred L φ (s * h + (1 - s) * q) (feasible H s) = ∅ ↔ s = 0 ∧ 1 ≤ q := by
  rcases hs.eq_or_lt with he | hp
  · subst s
    have heq : feasible H 0 = Ici 0 := by
      ext m
      simp [feasible, hH]
    simp [heq, no_ceiling_iff hL hφ]
  · rw [staffing hL hφ hH hp]
    exact iff_of_false (Set.singleton_ne_empty _) (fun e ↦ hp.ne' e.1)

/-- A capacity is filled by some feasible mix that prefers that scale to
any smaller scale at the same mix. The mix may change with capacity. -/
def fills (L φ H h q B : ℝ) : Prop :=
  ∃ s ∈ Icc (0 : ℝ) 1, B * s ≤ H ∧
    B ∈ preferred L φ (s * h + (1 - s) * q) (Icc 0 B)

/-- A uniform bound across all workforce mixes, even when humans are
supercritical. The advantage of scarce human coordination is stock-limited. -/
theorem uniform_bound {H h q : ℝ} (hL : 0 < L) (hφ : 0 < φ) (hq : q < 1)
    (hf : fills L φ H h q B) :
    B ≤ (φ + H * max (h - q) 0) / (1 - q) := by
  obtain ⟨s, hs, hstock, hbest⟩ := hf
  have hB : 0 ≤ B := hbest.1.1
  let u := s * h + (1 - s) * q
  have hsize : B * (1 - u) ≤ φ := by
    by_cases hu : u < 1
    · change B ∈ preferred L φ u (Icc 0 B) at hbest
      rw [capped hL hφ hB, ite_eq_left hu, mem_singleton_iff] at hbest
      have he : B ≤ peak φ u := hbest.le.trans (min_le_right _ _)
      rcases le_max_iff.mp he with hb | hb
      · exact (mul_nonpos_of_nonpos_of_nonneg hb (sub_pos.mpr hu).le).trans hφ.le
      · exact (le_div_iff₀ (sub_pos.mpr hu)).mp (by linarith)
    exact (mul_nonpos_of_nonneg_of_nonpos hB (sub_nonpos.mpr (le_of_not_gt hu))).trans hφ.le
  have he : B * s * (h - q) ≤ H * max (h - q) 0 :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_nonneg hB hs.1)).trans
      (mul_le_mul_of_nonneg_right hstock (le_max_right _ _))
  apply (le_div_iff₀ (sub_pos.mpr hq)).mpr
  unfold u at hsize
  linarith

/-- With finite human stock, arbitrarily large preferred capacities are
possible exactly from machine coordination one upward. The reverse direction
actually fills every capacity, with the pure machine mix. -/
theorem unbounded_iff {H h q : ℝ} (hL : 0 < L) (hφ : 0 < φ) (hH : 0 ≤ H) :
    (∀ R : ℝ, ∃ B > R, fills L φ H h q B) ↔ 1 ≤ q := by
  constructor
  · intro hall
    apply le_of_not_gt
    intro hq
    obtain ⟨B, hb, hf⟩ := hall ((φ + H * max (h - q) 0) / (1 - q))
    exact hb.not_ge (uniform_bound hL hφ hq hf)
  · intro hq R
    let B := max 0 R + 1
    have hB : 0 ≤ B := by unfold B; linarith [le_max_left (0 : ℝ) R]
    have hr : R < B := by unfold B; linarith [le_max_right (0 : ℝ) R]
    refine ⟨B, hr, 0, ⟨le_rfl, zero_le_one⟩, by rw [mul_zero]; exact hH, ?_⟩
    simp [capped hL hφ hB, hq.not_gt]

end MathEconLibExamples.CoaseanCeiling
