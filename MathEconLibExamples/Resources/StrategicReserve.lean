/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Tactic.Linarith

/-!
# Strategic mineral reserves under supply interruptions

Shortage and unit disruption loss may be correlated. A risk-neutral planner
holds divisible inventory for one period, then releases up to realized need.
Carrying cost is net of salvage. There is no replenishment within the period.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.StrategicReserve

open MathEconLib.Probability

variable {Ω : Type*} [Fintype Ω] (d : FinDist Ω) (s p : Ω → ℝ)

/-- Expected loss avoided by serving as much of each shortage as possible. -/
def benefit (x : ℝ) : ℝ := d.expect fun i ↦ p i * min x (s i)

/-- Value of adding inventory just above x. -/
def right (x : ℝ) : ℝ := d.expect fun i ↦ if x < s i then p i else 0

/-- Value lost by reducing positive inventory just below x. -/
def left (x : ℝ) : ℝ := d.expect fun i ↦ if x ≤ s i then p i else 0

variable {x y k : ℝ}

/-- Optimal releases respect both available reserves and realized shortfall. -/
theorem release (hs : ∀ i, 0 ≤ s i) (hp : ∀ i, 0 ≤ p i) (hx : 0 ≤ x) :
    IsGreatest {v | ∃ r : Ω → ℝ, (∀ i, 0 ≤ r i ∧ r i ≤ x ∧ r i ≤ s i) ∧
      v = d.expect (fun i ↦ p i * r i)} (benefit d s p x) := by
  refine ⟨⟨fun i ↦ min x (s i), fun i ↦ ⟨le_min hx (hs i), min_le_left _ _,
    min_le_right _ _⟩, rfl⟩, ?_⟩
  rintro _ ⟨r, h, rfl⟩
  exact d.expect_mono _ _ fun i ↦ mul_le_mul_of_nonneg_left
    (le_min (h i).2.1 (h i).2.2) (hp i)

/-- Exact willingness to pay for a larger stock. -/
theorem expansion (h : x ≤ y) :
    benefit d s p x + k ≤ benefit d s p y ↔
      k ≤ d.expect (fun i ↦ p i * min (y - x) (max 0 (s i - x))) := by
  have he (i : Ω) : p i * min (y - x) (max 0 (s i - x)) =
      p i * min y (s i) - p i * min x (s i) := by
    rw [← mul_sub]
    congr 1
    rcases le_total (s i) x with hi | hi
    · rw [min_eq_right (hi.trans h), min_eq_right hi, max_eq_left (sub_nonpos.mpr hi),
        min_eq_right (sub_nonneg.mpr h), sub_self]
    · rw [min_eq_left hi, max_eq_right (sub_nonneg.mpr hi), min_sub_sub_right]
  simp_rw [he]
  rw [FinDist.expect_sub, benefit, benefit]
  constructor <;> intro <;> linarith

private theorem scale (k : ℝ) (f : Ω → ℝ) :
    d.expect (fun i ↦ k * f i) = k * d.expect f := by
  rw [show (fun i ↦ k * f i) = k • f by ext; simp, d.expect_smul, smul_eq_mul]

theorem upper (hp : ∀ i, 0 ≤ p i) (h : x ≤ y) :
    benefit d s p y - benefit d s p x ≤ (y - x) * right d s p x := by
  rw [benefit, benefit, right, ← FinDist.expect_sub, ← scale]
  apply d.expect_mono
  intro i
  split
  · rename_i hi
    rw [min_eq_left hi.le, ← mul_sub, mul_comm (y - x)]
    exact mul_le_mul_of_nonneg_left (by linarith [min_le_left y (s i)]) (hp i)
  · rename_i hi
    rw [min_eq_right ((le_of_not_gt hi).trans h), min_eq_right (le_of_not_gt hi)]
    simp

theorem lower (hp : ∀ i, 0 ≤ p i) (h : x ≤ y) :
    (y - x) * left d s p y ≤ benefit d s p y - benefit d s p x := by
  rw [benefit, benefit, left, ← FinDist.expect_sub, ← scale]
  apply d.expect_mono
  intro i
  split
  · rename_i hi
    rw [min_eq_left hi, min_eq_left (h.trans hi), ← mul_sub, mul_comm]
  · rw [mul_zero, ← mul_sub]
    exact mul_nonneg (hp i) (sub_nonneg.mpr (min_le_min h le_rfl))

private theorem step {α : Type*} [Finite α] (f : α → ℝ) (b : ℝ) (hb : 0 < b) :
    ∃ z, 0 < z ∧ z ≤ b ∧ ∀ i, 0 < f i → z ≤ f i := by
  let _ := Fintype.ofFinite α
  let S := insert b ((Finset.univ.image f).filter fun u ↦ 0 < u)
  have hs : S.Nonempty := Finset.insert_nonempty _ _
  refine ⟨S.min' hs, ?_, S.min'_le b (Finset.mem_insert_self _ _), fun i hi ↦ ?_⟩
  · rcases Finset.mem_insert.mp (S.min'_mem hs) with he | he
    · exact hb.trans_eq he.symm
    · exact (Finset.mem_filter.mp he).2
  · exact S.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hi⟩))

/-- Exact marginal test, including atoms and the zero-stock boundary. -/
theorem optimal_iff (hp : ∀ i, 0 ≤ p i) (hx : 0 ≤ x) :
    IsMaxOn (fun u ↦ benefit d s p u - k * u) (Set.Ici 0) x ↔
      right d s p x ≤ k ∧ (0 < x → k ≤ left d s p x) := by
  constructor
  · intro h
    constructor
    · obtain ⟨z, hz, _, hs⟩ := step (fun i ↦ s i - x) 1 zero_lt_one
      have he : left d s p (x + z) = right d s p x := by
        unfold left right
        congr 1
        funext i
        by_cases hi : x < s i
        · have hl := hs i (sub_pos.mpr hi)
          rw [ite_eq_left (show x + z ≤ s i by linarith), ite_eq_left hi]
        · rw [ite_eq_right (show ¬ x + z ≤ s i by linarith), ite_eq_right hi]
      have hb := lower d s p hp (show x ≤ x + z by linarith)
      rw [he] at hb
      have ho : benefit d s p (x + z) - k * (x + z) ≤ benefit d s p x - k * x :=
        h (show x + z ∈ Set.Ici (0 : ℝ) from add_nonneg hx hz.le)
      apply le_of_mul_le_mul_left _ hz
      linarith
    · intro hx'
      obtain ⟨z, hz, hzx, hs⟩ := step (fun i ↦ x - s i) x hx'
      have he : right d s p (x - z) = left d s p x := by
        unfold left right
        congr 1
        funext i
        by_cases hi : x ≤ s i
        · rw [ite_eq_left (show x - z < s i by linarith), ite_eq_left hi]
        · have hl := hs i (sub_pos.mpr (lt_of_not_ge hi))
          rw [ite_eq_right (show ¬ x - z < s i by linarith), ite_eq_right hi]
      have hb := upper d s p hp (show x - z ≤ x by linarith)
      rw [he] at hb
      have ho : benefit d s p (x - z) - k * (x - z) ≤ benefit d s p x - k * x :=
        h (show x - z ∈ Set.Ici (0 : ℝ) from sub_nonneg.mpr hzx)
      apply le_of_mul_le_mul_left _ hz
      linarith
  · rintro ⟨hr, hl⟩ y hy
    change 0 ≤ y at hy
    change benefit d s p y - k * y ≤ benefit d s p x - k * x
    rcases le_or_gt x y with h | h
    · linarith [upper d s p hp h, mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr h)]
    · linarith [lower d s p hp h.le,
        mul_le_mul_of_nonneg_left (hl (hy.trans_lt h)) (sub_nonneg.mpr h.le)]

/-- A positive stock strictly beats no stock exactly when the cost of
carrying a unit is below the expected loss on positive-shortage states. -/
theorem stockpile_iff (hp : ∀ i, 0 ≤ p i) :
    (∃ u, 0 < u ∧ k * u < benefit d s p u - benefit d s p 0) ↔
      k < right d s p 0 := by
  constructor
  · rintro ⟨u, hu, h⟩
    have hb := upper d s p hp hu.le
    apply lt_of_mul_lt_mul_left _ hu.le
    linarith
  · intro h
    by_contra hn
    have ho : IsMaxOn (fun u ↦ benefit d s p u - k * u) (Set.Ici 0) 0 := by
      intro y hy
      change 0 ≤ y at hy
      change benefit d s p y - k * y ≤ benefit d s p 0 - k * 0
      rcases hy.eq_or_lt with rfl | hpos
      · exact le_rfl
      · have hh := le_of_not_gt (show ¬ k * y < benefit d s p y - benefit d s p 0 from
          fun he ↦ hn ⟨y, hpos, he⟩)
        linarith
    exact h.not_ge ((optimal_iff d s p hp le_rfl).mp ho).1

end MathEconLibExamples.StrategicReserve
