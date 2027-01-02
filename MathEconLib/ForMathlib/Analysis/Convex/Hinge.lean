/-
Copyright (c) 2026 Jingyuan Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingyuan Li
-/
module

public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convex functions on finitely many points as sums of hinges

On a finite set `P` of real numbers, a convex function `φ` agrees with an affine function plus a
nonnegative combination of the hinge functions `z ↦ max (k - z) 0` with kinks `k ∈ P`. The affine
slope is the slope of the secant through the two largest points of `P`, and zero when `P` has at
most one point. The hinge weights are the increases of consecutive secant slopes, so convexity makes
them nonnegative. Because the slope is the rightmost secant, it is nonnegative when `φ` is monotone
on `P` and nonpositive when `φ` is antitone on `P`.

Applied to `-u` for a monotone concave utility `u`, this writes `u` on `P` as an affine function
with nonnegative slope minus a nonnegative combination of hinges. Expected-utility comparisons
then reduce to comparisons of expected hinges, the expected shortfalls `E (k - X)⁺`.

## Main statements

* `ConvexOn.exists_eq_affine_add_sum_hinge`: The finite hinge decomposition, with the sign of the
  affine slope under monotonicity or antitonicity on the points.

## Tags

convex function, hinge function, piecewise linear interpolation, expected shortfall
-/

@[expose] public section

open Finset

/-- Hinge terms with kinks at or below `t` vanish at `t`. -/
private theorem sum_hinge_eq_zero {Q : Finset ℝ} (v : ℝ → ℝ) {t : ℝ} (hQ : ∀ k ∈ Q, k ≤ t) :
    ∑ k ∈ Q, v k * max (k - t) 0 = 0 :=
  sum_eq_zero fun k hk => by rw [max_eq_right (by linarith [hQ k hk]), mul_zero]

/-- The induction behind `ConvexOn.exists_eq_affine_add_sum_hinge`. Besides the decomposition, it
records that the slope is a secant from the largest point to a smaller point of `P`, or zero when
`P` has a single point. -/
private theorem hinge_aux {s : Set ℝ} {φ : ℝ → ℝ} (hφ : ConvexOn ℝ s φ) (P : Finset ℝ)
    (hP : ↑P ⊆ s) :
    ∃ (a c : ℝ) (w : ℝ → ℝ), (∀ k, 0 ≤ w k) ∧
      (∀ z ∈ P, φ z = c + a * z + ∑ k ∈ P, w k * max (k - z) 0) ∧
      ∀ m ∈ P, (∀ z ∈ P, z ≤ m) →
        (∃ y ∈ P, y < m ∧ a * (m - y) = φ m - φ y) ∨ ((∀ z ∈ P, z = m) ∧ a = 0) := by
  classical
  induction P using Finset.induction_on_max with
  | empty => exact ⟨0, 0, 0, fun _ => le_rfl, by simp, by simp⟩
  | insert b P hb ih =>
    have hPs : (↑P : Set ℝ) ⊆ s := fun z hz => hP (mem_insert_of_mem hz)
    have hbs : b ∈ s := hP (mem_insert_self b P)
    have hbP : b ∉ P := fun h => lt_irrefl b (hb b h)
    -- The new point `b` is the only maximum of `insert b P`.
    have hbmax : ∀ m ∈ insert b P, (∀ z ∈ insert b P, z ≤ m) → m = b := by
      intro m hm hle
      rcases mem_insert.mp hm with rfl | hm
      · rfl
      · exact absurd (hle b (mem_insert_self b P)) (not_le.mpr (hb m hm))
    obtain ⟨a, c, w, hw, hrep, hinv⟩ := ih hPs
    rcases P.eq_empty_or_nonempty with rfl | hne
    · refine ⟨0, φ b, 0, fun _ => le_rfl, fun z hz => ?_, fun m hm hle => ?_⟩
      · rw [mem_insert, eq_comm] at hz
        simp [hz.resolve_right (notMem_empty z)]
      · obtain rfl := hbmax m hm hle
        exact Or.inr ⟨fun z hz => by simpa using hz, rfl⟩
    have hmP : P.max' hne ∈ P := P.max'_mem hne
    have hle : ∀ z ∈ P, z ≤ P.max' hne := fun z hz => P.le_max' z hz
    have hmb : P.max' hne < b := hb _ hmP
    -- The new slope is the secant from the old maximum to `b`.
    have hslope : (φ b - φ (P.max' hne)) / (b - P.max' hne) * (b - P.max' hne) =
        φ b - φ (P.max' hne) := div_mul_cancel₀ _ (sub_ne_zero.mpr hmb.ne')
    have hinv' : ∀ m ∈ insert b P, (∀ z ∈ insert b P, z ≤ m) →
        (∃ y ∈ insert b P, y < m ∧
          (φ b - φ (P.max' hne)) / (b - P.max' hne) * (m - y) = φ m - φ y) ∨
        ((∀ z ∈ insert b P, z = m) ∧ (φ b - φ (P.max' hne)) / (b - P.max' hne) = 0) := by
      intro m hm hle'
      obtain rfl := hbmax m hm hle'
      exact Or.inl ⟨P.max' hne, mem_insert_of_mem hmP, hmb, hslope⟩
    rcases hinv _ hmP hle with ⟨y, hyP, hym, hya⟩ | ⟨hall, -⟩
    · -- Two or more points: raise the weight at the old maximum by the increase in slope.
      set a' := (φ b - φ (P.max' hne)) / (b - P.max' hne) with ha'
      have haa : a ≤ a' := by
        rw [eq_div_of_mul_eq (sub_ne_zero.mpr hym.ne') hya, ha']
        exact hφ.slope_mono_adjacent (hPs hyP) hbs hym hmb
      refine ⟨a', c - (a' - a) * P.max' hne,
        fun k => if k = b then 0 else if k = P.max' hne then w k + (a' - a) else w k,
        fun k => ?_, fun z hz => ?_, hinv'⟩
      · dsimp only
        split_ifs
        · exact le_rfl
        · linarith [hw k]
        · exact hw k
      have hsplit : ∀ t, ∑ k ∈ P, (if k = b then 0 else
            if k = P.max' hne then w k + (a' - a) else w k) * max (k - t) 0 =
          ∑ k ∈ P, w k * max (k - t) 0 + (a' - a) * max (P.max' hne - t) 0 := by
        intro t
        rw [← add_sum_erase P _ hmP, ← add_sum_erase P _ hmP, ite_eq_right hmb.ne, ite_eq_left rfl,
          sum_congr rfl fun k hk => by
            rw [ite_eq_right (hb k (mem_of_mem_erase hk)).ne, ite_eq_right (ne_of_mem_erase hk)]]
        ring
      rw [sum_insert hbP]
      beta_reduce
      rw [ite_eq_left rfl, zero_mul, zero_add, hsplit]
      rcases mem_insert.mp hz with rfl | hzP
      · have h1 := hrep _ hmP
        rw [sum_hinge_eq_zero w hle, add_zero] at h1
        rw [sum_hinge_eq_zero w (fun k hk => (hb k hk).le),
          max_eq_right (by linarith : P.max' hne - z ≤ 0)]
        linarith [hslope]
      · rw [max_eq_left (by linarith [hle z hzP] : 0 ≤ P.max' hne - z), hrep z hzP]
        ring
    · -- A single point: interpolate the two points by the secant alone.
      refine ⟨_, φ (P.max' hne) - (φ b - φ (P.max' hne)) / (b - P.max' hne) * P.max' hne, 0,
        fun _ => le_rfl, fun z hz => ?_, hinv'⟩
      simp only [Pi.zero_apply, zero_mul, sum_const_zero, add_zero]
      rcases mem_insert.mp hz with rfl | hzP
      · linarith [hslope]
      · rw [hall z hzP]
        ring

/-- **Finite hinge decomposition of a convex function.** On a finite set `P` of points in a
domain where `φ` is convex, `φ` is an affine function plus a nonnegative combination of the hinges
`z ↦ max (k - z) 0` with kinks `k ∈ P`.

The proof chooses `a` as the rightmost secant, or zero when `P` has at most one point. The
statement gives callers the sign of `a`: nonnegative when `φ` is monotone on `P`, and nonpositive
when `φ` is antitone on `P`. Applied to `-u` for a monotone concave `u`, the second case gives `u`
an affine part with nonnegative slope. -/
theorem ConvexOn.exists_eq_affine_add_sum_hinge {s : Set ℝ} {φ : ℝ → ℝ} (hφ : ConvexOn ℝ s φ)
    (P : Finset ℝ) (hP : ↑P ⊆ s) :
    ∃ (a c : ℝ) (w : ℝ → ℝ), (∀ k, 0 ≤ w k) ∧
      (∀ z ∈ P, φ z = c + a * z + ∑ k ∈ P, w k * max (k - z) 0) ∧
      (MonotoneOn φ P → 0 ≤ a) ∧ (AntitoneOn φ P → a ≤ 0) := by
  rcases P.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, 0, 0, fun _ => le_rfl, by simp, fun _ => le_rfl, fun _ => le_rfl⟩
  obtain ⟨a, c, w, hw, hrep, hinv⟩ := hinge_aux hφ P hP
  have hmP : P.max' hne ∈ P := P.max'_mem hne
  rcases hinv _ hmP (fun z hz => P.le_max' z hz) with ⟨y, hyP, hym, hya⟩ | ⟨-, ha⟩
  · have hpos : 0 < P.max' hne - y := sub_pos.mpr hym
    refine ⟨a, c, w, hw, hrep, fun hmono => ?_, fun hanti => ?_⟩
    · have h := hmono hyP hmP hym.le
      nlinarith
    · have h := hanti hyP hmP hym.le
      nlinarith
  · exact ⟨a, c, w, hw, hrep, fun _ => ha.ge, fun _ => ha.le⟩
