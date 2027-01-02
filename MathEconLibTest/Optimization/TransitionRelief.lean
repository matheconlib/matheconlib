/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib

/-!
# TransitionRelief public API and application
-/

public section

open MathEconLib.Optimization.TransitionRelief

namespace MathEconLibTest.Optimization.TransitionRelief

/-- The second worker gains one from replacement employment. -/
def losses (i : Bool) : ℝ := if i then 4 else -1

example : IsLeast {z : ℝ | ∃ (w : Bool → ℝ) (g : ℝ), (∀ i, 0 ≤ w i ∧ losses i ≤ w i) ∧
    0 ≤ g ∧ 6 ≤ z ∧ (∑ i, w i) + g = z} 6 := by
  have h := least_joint losses 6
  rw [show max (∑ i, max 0 (losses i)) 6 = 6 by norm_num [Fintype.sum_bool, losses]] at h
  exact h

example : IsLeast {z : ℝ | ∃ (w : Bool → ℝ) (g : ℝ), (∀ i, 0 ≤ w i ∧ losses i ≤ w i) ∧
    0 ≤ g ∧ 6 ≤ g ∧ (∑ i, w i) + g = z} 10 := by
  have h := least_separate losses (show (0 : ℝ) ≤ 6 by norm_num)
  rw [show (∑ i, max 0 (losses i)) + 6 = 10 by norm_num [Fintype.sum_bool, losses]] at h
  exact h

example (a f : ℝ) : a + f - max a f = min a f := separation_premium a f

example (a f : ℝ) {e : ℝ} (he : 0 ≤ e) :
    max a (f + e) - max a f ≤ e := floor_increase_le a f he

end MathEconLibTest.Optimization.TransitionRelief
