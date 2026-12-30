/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

import MathEconLib.ForMathlib.Order.AntitoneFixedPoint
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Error bounds for a trial fixed point -/

open Set

/-- Equality holds for a constant response, so the coefficient one is sharp. -/
example (c t : ℝ) :
    let F := fun _ : ℝ ↦ c
    |t - c| ≤ |F t - t| ∧ |F t - t| = |t - c| := by
  dsimp only
  have ha : AntitoneOn (fun _ : ℝ ↦ c) univ := fun _ _ _ _ _ ↦ le_rfl
  exact ⟨ha.abs_sub_le_abs_residual_of_fixedPoint (mem_univ t) (mem_univ c) rfl, abs_sub_comm _ _⟩

/-- The certificate holds although repeated evaluation from zero cycles. -/
example :
    let F := fun t : ℝ ↦ 1 - t
    F 0 = 1 ∧ F 1 = 0 ∧ ∀ t, |t - 1 / 2| ≤ |F t - t| := by
  have ha : AntitoneOn (fun t : ℝ ↦ 1 - t) univ :=
    fun _ _ _ _ h ↦ sub_le_sub_left h _
  exact ⟨by norm_num, by norm_num, fun t ↦
    ha.abs_sub_le_abs_residual_of_fixedPoint (mem_univ t) (mem_univ (1 / 2)) (by norm_num)⟩
