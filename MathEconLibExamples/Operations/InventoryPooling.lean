/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Tactic.Linarith

/-!
# When does inventory pooling strictly reduce expected shortages?

Sites stock a homogeneous good before demand is observed. In each joint state,
x i is demand less stock at site i. Compare isolated sites with costless,
unlimited transfers after observing the state. The distribution may correlate
demands arbitrarily. Stock levels are held fixed across the comparison.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.InventoryPooling

open MathEconLib.Probability Finset

variable {I Ω : Type*} [Fintype I] [Fintype Ω]

/-- Unmet demand if no transfers are possible. -/
def isolated (x : I → ℝ) : ℝ := ∑ i, max (x i) 0

/-- Unmet demand when all sites share a single stock. -/
def pooled (x : I → ℝ) : ℝ := max (∑ i, x i) 0

/-- Transfers match the short side of the market, state by state. -/
theorem saved (x : I → ℝ) :
    isolated x - pooled x = min (isolated x) (isolated (-x)) := by
  have h : (∑ i, x i) = isolated x - isolated (-x) := by
    unfold isolated
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.neg_apply]
    rcases le_total (x i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  unfold pooled
  rw [h]
  rcases le_total (isolated x) (isolated (-x)) with hl | hl
  · rw [max_eq_right (sub_nonpos.mpr hl), sub_zero, min_eq_left hl]
  · rw [max_eq_left (sub_nonneg.mpr hl), min_eq_right hl, sub_sub_cancel]

private theorem shortage_pos (x : I → ℝ) : 0 < isolated x ↔ ∃ i, 0 < x i := by
  unfold isolated
  rw [sum_pos_iff_of_nonneg (fun i _ ↦ le_max_right _ _)]
  simp

/-- The exact maximum break-even fee for a risk-neutral operator with unit
shortage penalty is the expected volume of matched transfers. -/
theorem breakEven (d : FinDist Ω) (x : Ω → I → ℝ) (fee : ℝ) :
    d.expect (fun s ↦ pooled (x s)) + fee ≤ d.expect (fun s ↦ isolated (x s)) ↔
      fee ≤ d.expect (fun s ↦ min (isolated (x s)) (isolated (-(x s)))) := by
  simp only [← saved, FinDist.expect_sub]
  constructor <;> intro h <;> linarith

/-- A shortage and a surplus must coexist in one positive-probability state.
Separate marginal evidence of shortages and surpluses is insufficient. -/
theorem strict_iff (d : FinDist Ω) (x : Ω → I → ℝ) :
    d.expect (fun s ↦ pooled (x s)) < d.expect (fun s ↦ isolated (x s)) ↔
      ∃ s, 0 < d.pmf s ∧ (∃ i, 0 < x s i) ∧ (∃ j, x s j < 0) := by
  have hn (y : I → ℝ) : 0 ≤ isolated y := sum_nonneg fun _ _ ↦ le_max_right _ _
  rw [← sub_pos, ← FinDist.expect_sub, FinDist.expect_eq_sum]
  simp only [smul_eq_mul, saved]
  rw [sum_pos_iff_of_nonneg (fun s _ ↦ mul_nonneg (d.nonneg s) (le_min (hn _) (hn _)))]
  simp only [mem_univ, true_and, mul_pos_iff, not_lt_of_ge (d.nonneg _), false_and, or_false,
    lt_min_iff, shortage_pos, Pi.neg_apply, neg_pos]

end MathEconLibExamples.InventoryPooling
