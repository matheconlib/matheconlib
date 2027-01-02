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
# A fleet commitment before electricity prices are known

Each independent site can remain passive or adopt a powered technology. Savings
relative to passive operation fall weakly with the tariff. A planner commits a
divisible fraction x to powered operation before observing the common tariff.
Bills add across sites. There are no fixed costs shared between sites.
Regret is per-site cost above the best choice with perfect tariff information.
-/

@[expose] public section

namespace MathEconLibExamples.TariffHedge

noncomputable section

/-- The informed benchmark earns the positive part of the active saving. -/
def regret (saving x : ℝ) := max 0 saving - x * saving

/-- A uniform guarantee over all tariffs in a closed interval. -/
def Bound (saving : ℝ → ℝ) (lo hi x B : ℝ) : Prop :=
  ∀ t, lo ≤ t → t ≤ hi → regret (saving t) x ≤ B

/-- The two losses when the preferred technology switches between the endpoints. -/
def worst (a b x : ℝ) := max ((1 - x) * a) (x * b)

variable {s : ℝ → ℝ} {l h a b x : ℝ}

/-- Only the two extremes need checking, even with nonlinear monotone savings. -/
theorem bound_iff (hs : Antitone s) (hl : l ≤ h) (ha : 0 ≤ s l) (hb : s h ≤ 0)
    (hx : 0 ≤ x) (hy : x ≤ 1) (B : ℝ) :
    Bound s l h x B ↔ worst (s l) (-s h) x ≤ B := by
  rw [worst, max_le_iff]
  constructor
  · intro H
    have u := H l le_rfl hl
    have v := H h hl le_rfl
    rw [regret, max_eq_right ha] at u
    rw [regret, max_eq_left hb] at v
    constructor <;> linarith
  · rintro ⟨u, v⟩ t ht kt
    rw [regret, sub_le_iff_le_add, max_le_iff]
    exact ⟨by linarith [mul_le_mul_of_nonneg_left (hs kt) hx],
      by linarith [mul_le_mul_of_nonneg_left (hs ht) (sub_nonneg.mpr hy)]⟩

/-- Share assigned to active equipment. -/
def share (a b : ℝ) := a / (a + b)

/-- The sharp per-site regret guarantee. -/
def risk (a b : ℝ) := a * b / (a + b)

theorem share_interior (ha : 0 < a) (hb : 0 < b) :
    0 < share a b ∧ share a b < 1 := by
  exact ⟨div_pos ha (add_pos ha hb), (div_lt_one (add_pos ha hb)).mpr (by linarith)⟩

/-- At the proposed share both extreme tariffs deliver the same regret. -/
theorem equalized (ha : 0 < a) (hb : 0 < b) :
    (1 - share a b) * a = risk a b ∧ share a b * b = risk a b := by
  have he : share a b * (a + b) = a := div_mul_cancel₀ _ (add_pos ha hb).ne'
  have hr : share a b * b = risk a b := by rw [share, risk, div_mul_eq_mul_div]
  exact ⟨by linarith, hr⟩

/-- Exact loss from deviating in either direction, including asymmetric slopes. -/
theorem excess (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    worst a b x - risk a b =
      max ((share a b - x) * a) ((x - share a b) * b) := by
  obtain ⟨hu, hv⟩ := equalized ha hb
  rw [worst, ← max_sub_sub_right]
  congr 1 <;> linarith

/-- A guarantee at the minimax value forces the unique optimal allocation. -/
theorem sharp (ha : 0 < a) (hb : 0 < b) :
    worst a b x ≤ risk a b ↔ x = share a b := by
  rw [← sub_nonpos, excess ha hb, max_le_iff]
  constructor
  · rintro ⟨hu, hv⟩
    apply le_antisymm
    · exact le_of_not_gt fun h ↦ (not_lt_of_ge hv) (mul_pos (sub_pos.mpr h) hb)
    · exact le_of_not_gt fun h ↦ (not_lt_of_ge hu) (mul_pos (sub_pos.mpr h) ha)
  · rintro rfl
    simp

/-- No smaller bound can be guaranteed by any fraction. -/
theorem lower_bound (ha : 0 < a) (hb : 0 < b) (y : ℝ) :
    risk a b ≤ worst a b y := by
  by_contra! h
  have he := (sharp ha hb).mp h.le
  obtain ⟨hu, hv⟩ := equalized ha hb
  rw [he, worst, hu, hv, max_self] at h
  exact (lt_irrefl _ h)

/-- The optimal mixed fleet strictly improves on both homogeneous fleets. -/
theorem beats_pure (ha : 0 < a) (hb : 0 < b) :
    risk a b < min (worst a b 0) (worst a b 1) := by
  obtain ⟨hp, hq⟩ := share_interior ha hb
  obtain ⟨hu, hv⟩ := equalized ha hb
  rw [worst, worst]
  exact lt_min (lt_of_lt_of_le (by linarith [mul_pos hp ha]) (le_max_left _ _))
    (lt_of_lt_of_le (by linarith [mul_pos (sub_pos.mpr hq) hb]) (le_max_right _ _))

/-- The full decision problem, expressed directly against the informed benchmark. -/
theorem unique_hedge (hs : Antitone s) (hl : l ≤ h) (ha : 0 < s l) (hb : s h < 0) :
    ∃! y, 0 ≤ y ∧ y ≤ 1 ∧ Bound s l h y (risk (s l) (-s h)) := by
  have hn := neg_pos.mpr hb
  obtain ⟨hp, hq⟩ := share_interior ha hn
  refine ⟨share (s l) (-s h), ⟨hp.le, hq.le, ?_⟩, ?_⟩
  · exact (bound_iff hs hl ha.le hb.le hp.le hq.le _).mpr ((sharp ha hn).mpr rfl)
  · rintro y ⟨hy, hz, hd⟩
    exact (sharp ha hn).mp ((bound_iff hs hl ha.le hb.le hy hz _).mp hd)

/-- A powered system saves four before consuming four energy units. With tariffs
from zero to three, the unique robust allocation powers one third of the fleet. -/
theorem cooling (hx : 0 ≤ x) (hy : x ≤ 1) :
    Bound (fun t ↦ 4 - 4 * t) 0 3 x (8 / 3) ↔ x = 1 / 3 := by
  rw [bound_iff (by intro a b h; dsimp; linarith) (by norm_num)
    (by norm_num) (by norm_num) hx hy]
  norm_num [worst, max_le_iff]
  constructor
  · rintro ⟨u, v⟩
    linarith
  · rintro rfl
    norm_num

end

end MathEconLibExamples.TariffHedge
