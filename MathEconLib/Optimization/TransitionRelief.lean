/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Compensation after an ecological transition

For each displaced worker, loss is earnings before closure minus replacement earnings.
Workers receive nonnegative payments. The community can also receive a direct grant.
A local floor counts all worker payments at face value. The separate-program benchmark
requires the direct grant alone to meet that floor. Both models minimize public spending.
-/

public section

namespace MathEconLib.Optimization.TransitionRelief

variable {ι : Type*} [Fintype ι]

/-- Minimum payroll needed to cover losses without charging workers who gain. -/
theorem least_payroll (loss : ι → ℝ) :
    IsLeast ((fun w : ι → ℝ ↦ ∑ i, w i) '' {w | ∀ i, 0 ≤ w i ∧ loss i ≤ w i})
      (∑ i, max 0 (loss i)) := by
  refine ⟨⟨fun i ↦ max 0 (loss i), fun i ↦ ⟨le_max_left _ _, le_max_right _ _⟩, rfl⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact Finset.sum_le_sum fun i _ ↦ max_le (hw i).1 (hw i).2

/-- Credit for worker payments leaves only the residual to be paid as a direct grant.
The result includes an empty workforce and a nonbinding floor. -/
theorem least_joint (loss : ι → ℝ) (f : ℝ) :
    IsLeast {z : ℝ | ∃ (w : ι → ℝ) (g : ℝ), (∀ i, 0 ≤ w i ∧ loss i ≤ w i) ∧
      0 ≤ g ∧ f ≤ z ∧ (∑ i, w i) + g = z} (max (∑ i, max 0 (loss i)) f) := by
  let a := ∑ i, max 0 (loss i)
  obtain ⟨w, hw, he⟩ := (least_payroll loss).1
  change (∑ i, w i) = a at he
  refine ⟨⟨w, max a f - a, hw, sub_nonneg.mpr (le_max_left _ _), le_max_right _ _, ?_⟩, ?_⟩
  · change (∑ i, w i) + (max a f - a) = max a f
    linarith
  · rintro z ⟨v, g, hv, hg, hf, rfl⟩
    exact max_le (((least_payroll loss).2 ⟨v, hv, rfl⟩).trans
      (le_add_of_nonneg_right hg)) hf

/-- Without credit, the payroll and the nonnegative floor add. -/
theorem least_separate (loss : ι → ℝ) {f : ℝ} (hf : 0 ≤ f) :
    IsLeast {z : ℝ | ∃ (w : ι → ℝ) (g : ℝ), (∀ i, 0 ≤ w i ∧ loss i ≤ w i) ∧
      0 ≤ g ∧ f ≤ g ∧ (∑ i, w i) + g = z} ((∑ i, max 0 (loss i)) + f) := by
  obtain ⟨w, hw, he⟩ := (least_payroll loss).1
  refine ⟨⟨w, f, hw, hf, le_rfl, congrArg (· + f) he⟩, ?_⟩
  rintro z ⟨v, g, hv, _, hg, rfl⟩
  exact add_le_add ((least_payroll loss).2 ⟨v, hv, rfl⟩) hg

/-- The fiscal premium for separate programs is exactly the smaller obligation. -/
theorem separation_premium (a f : ℝ) : a + f - max a f = min a f := by
  rcases le_total a f with h | h
  · rw [max_eq_right h, min_eq_left h, add_sub_cancel_right]
  · rw [max_eq_left h, min_eq_right h, add_sub_cancel_left]

/-- Raising the floor by a nonnegative amount costs at most that increase. -/
theorem floor_increase_le (a f : ℝ) {e : ℝ} (he : 0 ≤ e) :
    max a (f + e) - max a f ≤ e := by
  rw [sub_le_iff_le_add']
  exact max_le ((le_max_left a f).trans (le_add_of_nonneg_right he))
    (add_le_add (le_max_right a f) le_rfl)

end MathEconLib.Optimization.TransitionRelief
