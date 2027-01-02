/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib.GameTheory.Approachability.Cone
import Mathlib.Tactic.NormNum

/-! # A scalar balancing game with no single action good in both directions -/

open MathEconLib.GameTheory.Approachability

-- The learner must choose the sign after observing the cumulative state.
-- At horizon one the distance is exactly one for either action.
example :
    ∃ play : ℝ → Bool, ∀ (S : ℕ → ℝ), S 0 = 0 →
      (∀ n, S (n + 1) = S n + (if play (S n) then 1 else -1)) →
      ∀ T : ℕ, 0 < T → |S T / T| ≤ 1 / Real.sqrt T := by
  let g : Bool → Unit → ℝ := fun a _ ↦ if a then 1 else -1
  have hr : ∀ r : ℝ, (∀ k ∈ ({0} : Set ℝ), inner ℝ r k ≤ 0) →
      ∃ a, ∀ b, inner ℝ r (g a b) ≤ 0 := by
    intro r _
    rcases le_total r 0 with h | h
    · exact ⟨true, fun _ ↦ by simpa [g, Real.inner_apply] using h⟩
    · exact ⟨false, fun _ ↦ by simpa [g, Real.inner_apply] using h⟩
  obtain ⟨play, hp⟩ := exists_cone_strategy (convex_singleton (0 : ℝ)) isClosed_singleton
    (Set.mem_singleton 0) (by simp) g (R := 1) (by norm_num)
    (by intro a b; cases a <;> norm_num [g]) hr
  refine ⟨play, fun S h0 hstep T ht ↦ ?_⟩
  obtain ⟨v, hv, h⟩ := hp (fun _ ↦ ()) S h0 hstep T ht
  rw [Set.mem_singleton_iff] at hv
  simpa [hv, smul_eq_mul, div_eq_inv_mul, Real.norm_eq_abs] using h

example (a : Bool) : |(if a then 1 else -1 : ℝ) - 0| = 1 := by
  cases a <;> norm_num
