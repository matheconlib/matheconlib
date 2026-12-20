/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Weighted sums supported on maximizers

Nonnegative weights `w` on a finite type are supported on maximizers of `f` exactly when
`∑ a, w a * f a` is at least `∑ a, v a * f a` for all nonnegative weights `v` with the same total.
The total may be zero, and the weights need not be normalized.

## Main statements

* `Fintype.sum_mul_le_sum_mul_of_forall_pos_le`: Weights supported on maximizers attain the
  largest weighted sum among nonnegative weights with the same total. This direction does not
  need the weights themselves to be nonnegative.
* `Fintype.le_of_pos_of_forall_sum_mul_le`: Conversely, weights attaining the largest weighted
  sum are supported on maximizers.
* `Fintype.forall_pos_le_iff_forall_sum_mul_le`: The two conditions are equivalent.

## Tags

weighted sum, maximizer, variational inequality
-/

@[expose] public section

open Finset

namespace Fintype

variable {α : Type*} [Fintype α] {w v f : α → ℝ}

/-- Weights supported on maximizers of `f` give at least the weighted sum of any nonnegative
weights with the same total. The weights `w` themselves need not be nonnegative. -/
theorem sum_mul_le_sum_mul_of_forall_pos_le (hv : ∀ a, 0 ≤ v a)
    (hsum : ∑ a, v a = ∑ a, w a) (h : ∀ a, 0 < w a → ∀ b, f b ≤ f a) :
    ∑ a, v a * f a ≤ ∑ a, w a * f a := by
  by_cases hpos : ∃ a, 0 < w a
  · obtain ⟨a₀, ha₀⟩ := hpos
    have hw' (a : α) : w a * f a₀ ≤ w a * f a := by
      rcases le_or_gt (w a) 0 with hle | ha
      · exact mul_le_mul_of_nonpos_left (h a₀ ha₀ a) hle
      · rw [le_antisymm (h a₀ ha₀ a) (h a ha a₀)]
    calc ∑ a, v a * f a ≤ ∑ a, v a * f a₀ :=
          Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (h a₀ ha₀ a) (hv a)
      _ = ∑ a, w a * f a₀ := by rw [← sum_mul, ← sum_mul, hsum]
      _ ≤ ∑ a, w a * f a := Finset.sum_le_sum fun a _ ↦ hw' a
  · push Not at hpos
    have hwsum : ∑ a, w a = 0 :=
      le_antisymm (Finset.sum_nonpos fun a _ ↦ hpos a)
        (hsum ▸ Finset.sum_nonneg fun a _ ↦ hv a)
    have hw0 (a : α) : w a = 0 :=
      (Finset.sum_eq_zero_iff_of_nonpos fun a _ ↦ hpos a).1 hwsum a (mem_univ a)
    have hv0 (a : α) : v a = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ hv a).1 (by rw [hsum, hwsum]) a (mem_univ a)
    simp [hw0, hv0]

/-- Nonnegative weights whose weighted sum of `f` is at least that of every other nonnegative
weights with the same total put positive weight only on maximizers of `f`. -/
theorem le_of_pos_of_forall_sum_mul_le (hw : ∀ a, 0 ≤ w a)
    (h : ∀ v : α → ℝ, (∀ a, 0 ≤ v a) → ∑ a, v a = ∑ a, w a →
      ∑ a, v a * f a ≤ ∑ a, w a * f a)
    {a : α} (ha : 0 < w a) (b : α) : f b ≤ f a := by
  classical
  -- Move all of the weight on `a` to `b`.
  let v : α → ℝ := fun c ↦ w c + (if c = b then w a else 0) - (if c = a then w a else 0)
  have hv : ∀ c, 0 ≤ v c := by
    intro c
    simp only [v]
    split_ifs <;> subst_vars <;> linarith [hw c, ha]
  have hsum : ∑ c, v c = ∑ c, w c := by
    simp [v, sum_sub_distrib, sum_add_distrib]
  have hmul : ∑ c, v c * f c = ∑ c, w c * f c + w a * f b - w a * f a := by
    simp [v, sub_mul, add_mul, ite_mul, sum_sub_distrib, sum_add_distrib]
  have := h v hv hsum
  rw [hmul] at this
  nlinarith

/-- Nonnegative weights are supported on maximizers of `f` exactly when they maximize the weighted
sum of `f` among nonnegative weights with the same total. -/
theorem forall_pos_le_iff_forall_sum_mul_le (hw : ∀ a, 0 ≤ w a) :
    (∀ a, 0 < w a → ∀ b, f b ≤ f a) ↔
      ∀ v : α → ℝ, (∀ a, 0 ≤ v a) → ∑ a, v a = ∑ a, w a →
        ∑ a, v a * f a ≤ ∑ a, w a * f a :=
  ⟨fun h _ hv hsum ↦ sum_mul_le_sum_mul_of_forall_pos_le hv hsum h,
    fun h _ ha ↦ le_of_pos_of_forall_sum_mul_le hw h ha⟩

end Fintype
