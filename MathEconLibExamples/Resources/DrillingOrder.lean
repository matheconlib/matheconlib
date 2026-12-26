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
# Sequential drilling with an option to stop

The first success pays a common prize and ends exploration. A failure leaves the
remaining independent prospects unchanged. Before each well the firm can quit for zero,
but cannot skip a well and drill a later one. Costs are paid regardless of success.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.DrillingOrder

/-- A prospect has a success probability and nonnegative sunk drilling cost. -/
structure Well where
  p : ℝ
  cost : ℝ
  prob : p ∈ Set.Icc (0 : ℝ) 1
  nonneg : 0 ≤ cost

/-- Expected payoff from committing to this well with continuation w on failure. -/
def drill (v : ℝ) (a : Well) (w : ℝ) := a.p * v - a.cost + (1 - a.p) * w

/-- Backward induction along the proposed drilling order. -/
def value (v : ℝ) : List Well → ℝ
  | [] => 0
  | a :: xs => max 0 (drill v a (value v xs))

variable (v : ℝ) (a b : Well)

/-- The swap gain when both wells will be attempted if needed. -/
theorem swap_gap (w : ℝ) :
    drill v a (drill v b w) - drill v b (drill v a w) =
      a.p * b.cost - b.p * a.cost := by
  unfold drill
  ring

theorem drill_mono : Monotone (drill v a) := by
  intro x y h
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr a.prob.2))

/-- The same priority comparison works with early stopping, even for zero probabilities. -/
theorem adjacent (xs : List Well) (h : b.p * a.cost ≤ a.p * b.cost) :
    value v (b :: a :: xs) ≤ value v (a :: b :: xs) := by
  simp only [value]
  apply max_le (le_max_left _ _)
  rcases le_total 0 (drill v a (value v xs)) with ha | ha
  · rw [max_eq_right ha]
    apply le_trans _ (le_max_right _ _)
    exact le_trans (sub_nonneg.mp (by rw [swap_gap]; exact sub_nonneg.mpr h))
      (drill_mono v a (le_max_right _ _))
  · rw [max_eq_left ha]
    have hw : 0 ≤ value v xs := by cases xs <;> simp [value]
    have hn : a.p * v - a.cost ≤ 0 := by
      unfold drill at ha
      linarith only [ha, mul_nonneg (sub_nonneg.mpr a.prob.2) hw]
    by_cases hb : b.p * v - b.cost ≤ 0
    · exact le_trans (by simpa [drill] using hb) (le_max_left _ _)
    have hp : a.p = 0 := by
      by_contra he
      have ht := mul_pos (lt_of_le_of_ne a.prob.1 (Ne.symm he)) (lt_of_not_ge hb)
      linarith only [ht, h, mul_nonpos_of_nonneg_of_nonpos b.prob.1 hn]
    have hbp : 0 < b.p := by
      rcases b.prob.1.eq_or_lt with he | he
      · rw [← he, zero_mul] at hb
        linarith [b.nonneg]
      · exact he
    have hc : a.cost = 0 := by
      rw [hp, zero_mul] at h
      exact le_antisymm (le_of_mul_le_mul_left (by simpa using h) hbp) a.nonneg
    apply le_trans _ (le_max_right _ _)
    simp only [drill, hp, hc, zero_mul, sub_zero, one_mul, zero_add]
    exact (drill_mono v b hw).trans (le_max_right _ _)

/-- Earlier wells can dampen the benefit of a swap but cannot reverse it. -/
theorem exchange (pre post : List Well) (h : b.p * a.cost ≤ a.p * b.cost) :
    value v (pre ++ b :: a :: post) ≤ value v (pre ++ a :: b :: post) := by
  induction pre with
  | nil => exact adjacent v a b post h
  | cons x xs ih =>
    simp only [List.cons_append, value]
    exact max_le_max le_rfl (drill_mono v x ih)

private def cheap : Well := ⟨1 / 2, 1, by norm_num, by norm_num⟩
private def costly : Well := ⟨1 / 2, 4, by norm_num, by norm_num⟩

example : value 10 [cheap, costly] = 4.5 ∧ value 10 [costly, cheap] = 3 := by
  norm_num [value, drill, cheap, costly]

example : value 1 [cheap, costly] = 0 ∧ value 1 [costly, cheap] = 0 := by
  norm_num [value, drill, cheap, costly]

end MathEconLibExamples.DrillingOrder
