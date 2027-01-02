/-
Copyright (c) 2026 Raphael Coelho, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Bo Cowgill
-/
module

public import MathEconLib.Probability.FinDist.Instruments
public import Mathlib.LinearAlgebra.Matrix.Notation

import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# When an unconditional pricing equation misses a conditional error

In two equally likely states the discounted gross returns are `3/2` and `1/2`.
A unit-bounded instrument based on the signal detects a pricing error of `1/2`.
This is the largest possible absolute moment. The signal has an unused third label.

In the same market, a separate position has reported expected profit 4. An adjustment
deducts the expected product of the pricing residual and a multiplier that lies in
`[0, 12]` and `[0, 8]` in the two observed cells. The adjusted expected profit lies in
`[1, 6]`. Allowing both signs with the same magnitudes gives `[-1, 9]`.

A second example has two states per observed label. The residual is nonzero everywhere,
yet every instrument based on those labels has moment zero. Observing the state instead
restores the missing information.
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLib.Examples.PricingErrors

/-- Two signals occur, each with probability `1/2`. -/
def signal : Fin 2 → Fin 3 := ![0, 1]

/-- A proposed stochastic discount factor. -/
noncomputable def discount : Fin 2 → ℝ := ![3 / 4, 1 / 2]

/-- Gross return on a unit investment. -/
noncomputable def gross : Fin 2 → ℝ := ![2, 1]

/-- The residual in the pricing equation `E[m R] = 1`. -/
noncomputable def residual (ω : Fin 2) : ℝ := discount ω * gross ω - 1

/-- Equal mass at the two states. -/
noncomputable def law : FinDist (Fin 2) := FinDist.uniform

theorem unconditional : law.expect (fun ω ↦ discount ω * gross ω) = 1 := by
  norm_num [law, FinDist.expect_eq_sum, FinDist.uniform_pmf, Fin.sum_univ_two, discount, gross]

theorem unused : law.probEvent {ω | signal ω = 2} = 0 := by
  have he : {ω | signal ω = 2} = ∅ := by
    ext ω
    fin_cases ω <;> simp [signal]
  simp [he, FinDist.probEvent]

/-- Signed cell contributions, including the unused label. -/
theorem contribution (i : Fin 3) :
    law.probEvent {ω | signal ω = i} *
      (law.conditionalOnOrSelf {ω | signal ω = i}).expect residual = ![1 / 4, -1 / 4, 0] i := by
  rw [← smul_eq_mul, FinDist.probEvent_smul_expect_conditionalOnOrSelf]
  fin_cases i <;>
    norm_num [law, FinDist.expect_eq_sum, FinDist.uniform_pmf, Fin.sum_univ_two, signal,
      residual, discount, gross]

/-- A sign instrument attains a nonzero moment even though the unweighted mean is zero. -/
theorem detects :
    (∀ i, |(![1, -1, 0] : Fin 3 → ℝ) i| ≤ 1) ∧
      law.expect (fun ω ↦ (![1, -1, 0] : Fin 3 → ℝ) (signal ω) * residual ω) = 1 / 2 := by
  constructor
  · intro i
    fin_cases i <;> norm_num
  · norm_num [law, FinDist.expect_eq_sum, FinDist.uniform_pmf, Fin.sum_univ_two, signal,
      residual, discount, gross]

/-- Apply the general bound, including attainment, to this market. -/
theorem maximum :
    IsGreatest {r : ℝ | ∃ z : Fin 3 → ℝ, (∀ i, |z i| ≤ 1) ∧
      |law.expect (fun ω ↦ z (signal ω) * residual ω)| = r} (1 / 2) := by
  have h := law.isGreatest_abs_expect_instrument_mul signal residual
  simp_rw [contribution] at h
  norm_num [Fin.sum_univ_three] at h
  exact h

/-- Expected profit after deducting a signal-dependent multiple of the pricing residual. -/
noncomputable def adjustedProfit (z : Fin 3 → ℝ) : ℝ :=
  4 - law.expect (fun ω ↦ z (signal ω) * residual ω)

private theorem image_adjustedProfit_Icc (l u : Fin 3 → ℝ) (h : l ≤ u) :
    let a : Fin 3 → ℝ := ![1 / 4, -1 / 4, 0]
    adjustedProfit '' Set.Icc l u =
      Set.Icc (4 - ∑ i, max (a i * l i) (a i * u i))
        (4 - ∑ i, min (a i * l i) (a i * u i)) := by
  dsimp only
  have himage := law.image_expect_instrument_mul_Icc signal residual l u h
  simp_rw [contribution] at himage
  change ((fun x : ℝ ↦ 4 - x) ∘
    (fun z : Fin 3 → ℝ ↦ law.expect (fun ω ↦ z (signal ω) * residual ω))) '' _ = _
  rw [Set.image_comp, himage, Set.image_const_sub_Icc]

/-- Nonnegative corrections give bias between `-2` and `3`. The unused label's bound
of `7` has zero weight, and every adjusted profit between `1` and `6` is attained. -/
theorem image_adjustedProfit_nonneg_correction :
    adjustedProfit '' Set.Icc 0 ![12, 8, 7] = Set.Icc 1 6 := by
  rw [image_adjustedProfit_Icc]
  · norm_num [Fin.sum_univ_three, min_def, max_def]
  · intro i
    fin_cases i <;> norm_num

/-- The same magnitudes without the direction restriction allow negative adjusted profit. -/
theorem image_adjustedProfit_symmetric_correction :
    adjustedProfit '' Set.Icc (-![12, 8, 7]) ![12, 8, 7] = Set.Icc (-1) 9 := by
  rw [image_adjustedProfit_Icc]
  · norm_num [Fin.sum_univ_three, min_def, max_def]
  · intro i
    fin_cases i <;> norm_num

/-- The two states in each cell have opposite residuals. -/
def coarse : Fin 4 → Fin 2 := ![0, 0, 1, 1]

/-- A residual of unit magnitude in all four states. -/
noncomputable def error : Fin 4 → ℝ := ![1, -1, -1, 1]

theorem coarse_zero (z : Fin 2 → ℝ) :
    FinDist.uniform.expect (fun ω ↦ z (coarse ω) * error ω) = 0 := by
  norm_num [FinDist.expect_eq_sum, FinDist.uniform_pmf, Fin.sum_univ_succ, coarse, error]

/-- On every cell of positive probability the conditional mean is zero. -/
theorem conditional_zero (i : Fin 2) (hi : 0 < FinDist.uniform.probEvent {ω | coarse ω = i}) :
    (FinDist.uniform.conditionalOn {ω | coarse ω = i} hi).expect error = 0 :=
  (FinDist.uniform.forall_expect_instrument_smul_eq_zero_iff coarse error).mp coarse_zero i hi

theorem fine_detects :
    (∀ ω, |error ω| = 1) ∧ FinDist.uniform.expect (fun ω ↦ error ω * error ω) = 1 := by
  constructor
  · intro ω
    fin_cases ω <;> norm_num [error]
  · norm_num [FinDist.expect_eq_sum, FinDist.uniform_pmf, Fin.sum_univ_succ, error]

end MathEconLib.Examples.PricingErrors
