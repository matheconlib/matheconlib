/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib
import Mathlib.Tactic.Linarith

/-! Reward sensitivity signatures and a sharp perpetual income example. -/

set_option linter.privateModule false

open MathEconLib.DynamicProgramming.StochasticBellman MathEconLib.Probability NNReal

variable {S A : Type*} [Fintype S] (M N : Model S A) (β : ℝ≥0)
    {ε : ℝ} (hmenu : M.menu = N.menu)
    (hrow : ∀ s a, a ∈ M.menu s → M.row s a = N.row s a)
    (hr : ∀ s a, a ∈ M.menu s → |M.reward s a - N.reward s a| ≤ ε)

include hmenu hrow hr in
example (v : S → ℝ) (s : S) : |bellman M β v s - bellman N β v s| ≤ ε :=
  abs_bellman_sub_le_of_reward M N β hmenu hrow hr v s

include hmenu hrow hr in
example (hβ : β < 1) (hε : 0 ≤ ε) :
    ‖valueFunction M β hβ - valueFunction N β hβ‖ ≤ ε / (1 - (β : ℝ)) :=
  norm_valueFunction_sub_le_of_reward M N β hmenu hrow hr hβ hε

private noncomputable def income (r : ℝ) : Model Unit Unit where
  menu := fun _ => {()}
  available := fun _ => Finset.singleton_nonempty _
  reward := fun _ _ => r
  row := fun _ _ => FinDist.pure ()

/-- A permanent increase in income attains the bound at every discount below one. -/
example (hβ : β < 1) (hε : 0 ≤ ε) (r : ℝ) :
    |valueFunction (income (r + ε)) β hβ () - valueFunction (income r) β hβ ()| =
      ε / (1 - (β : ℝ)) := by
  have eq (x : ℝ) : x + (β : ℝ) * valueFunction (income x) β hβ () =
      valueFunction (income x) β hβ () := by
    have h := congrFun (fixed (income x) β hβ) ()
    simpa only [bellman, income, Finset.sup'_singleton, score, FinDist.expect_pure] using h
  have hp := sub_pos.mpr (NNReal.coe_lt_one.mpr hβ)
  have diff : valueFunction (income (r + ε)) β hβ () - valueFunction (income r) β hβ () =
      ε / (1 - (β : ℝ)) := by
    apply (eq_div_iff hp.ne').mpr
    linarith only [eq (r + ε), eq r]
  rw [diff, abs_of_nonneg (div_nonneg hε hp.le)]
