/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.DynamicProgramming.StochasticBellman
import MathEconLib.ForMathlib.Order.LipschitzSupremum
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Sensitivity of discounted value to reward errors

A common error budget for feasible rewards survives maximization. At a discounted
fixed point the same budget accumulates at the geometric rate. Transition laws
need agree only on feasible actions. No mixing or unique optimizer is required.
-/

@[expose] public section

open NNReal

namespace MathEconLib.DynamicProgramming.StochasticBellman

variable {S A : Type*} [Fintype S] (M N : Model S A) (β : ℝ≥0)
    {ε : ℝ} (hmenu : M.menu = N.menu)
    (hrow : ∀ s a, a ∈ M.menu s → M.row s a = N.row s a)
    (hr : ∀ s a, a ∈ M.menu s → |M.reward s a - N.reward s a| ≤ ε)

include hmenu hrow hr

/-- With a common continuation, a reward error passes through the optimal update. -/
theorem abs_bellman_sub_le_of_reward (v : S → ℝ) (s : S) :
    |bellman M β v s - bellman N β v s| ≤ ε := by
  simp only [bellman, Finset.sup'_eq_csSup_image, ← hmenu]
  apply abs_sSup_image_sub_le _ (Finset.coe_nonempty.mpr (M.available s))
  intro a ha
  unfold score
  rw [hrow s a ha, add_sub_add_right_eq_sub]
  exact hr s a ha

/-- A per-period reward error of at most ε changes optimal discounted value by
at most ε / (1 − β) in sup norm, even if the maximizing action changes. -/
theorem norm_valueFunction_sub_le_of_reward (hβ : β < 1) (hε : 0 ≤ ε) :
    ‖valueFunction M β hβ - valueFunction N β hβ‖ ≤ ε / (1 - (β : ℝ)) := by
  have residual (v : S → ℝ) :
      ‖v - valueFunction N β hβ‖ ≤ ‖v - bellman N β v‖ / (1 - (β : ℝ)) := by
    simpa only [dist_eq_norm, valueFunction] using (contracts N β hβ).dist_fixedPoint_le v
  refine (residual _).trans (div_le_div_of_nonneg_right ?_
    (sub_nonneg.mpr (NNReal.coe_lt_one.mpr hβ).le))
  rw [pi_norm_le_iff_of_nonneg hε]
  intro s
  rw [Pi.sub_apply, Real.norm_eq_abs]
  have h := abs_bellman_sub_le_of_reward M N β hmenu hrow hr (valueFunction M β hβ) s
  rwa [fixed] at h

end MathEconLib.DynamicProgramming.StochasticBellman
