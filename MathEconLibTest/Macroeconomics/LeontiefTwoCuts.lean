/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLibExamples.Macroeconomics.LeontiefTwoCuts
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! Two feasible off-diagonal cuts in a two-sector recycling loop. -/

set_option linter.privateModule false

open Matrix MathEconLibExamples.Leontief.TwoCuts

private noncomputable def X : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, -(1 / 2); -(1 / 2), 1]

private noncomputable def L : Matrix (Fin 2) (Fin 2) ℝ :=
  !![4 / 3, 2 / 3; 2 / 3, 4 / 3]

private theorem X_inv : X⁻¹ = L := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [X, L, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.one_apply]

private theorem X_unit : IsUnit X :=
  X.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (by
    norm_num [X, Matrix.det_fin_two_of]))

-- Both cuts remove the entire original off-diagonal input coefficients.
private theorem X_cut : X + Matrix.single 0 1 (1 / 2) + Matrix.single 1 0 (1 / 2) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [X, Matrix.add_apply, Matrix.single_apply,
    Matrix.one_apply]

-- The 2 × 2 feedback determinant is positive, and the exact updater returns the unit matrix.
example : denominator (1 + (1 / 2) * X⁻¹ 1 0) (1 + (1 / 2) * X⁻¹ 0 1)
    (X⁻¹ 1 1) (X⁻¹ 0 0) (1 / 2) (1 / 2) = 4 / 3 := by
  rw [X_inv]
  norm_num [denominator, L]

example : inverseFromFeedback X 0 1 1 0 (1 / 2) (1 / 2) = 1 := by
  have hd : denominator (1 + (1 / 2) * X⁻¹ 1 0) (1 + (1 / 2) * X⁻¹ 0 1)
      (X⁻¹ 1 1) (X⁻¹ 0 0) (1 / 2) (1 / 2) ≠ 0 := by
    rw [X_inv]
    norm_num [denominator, L]
  rw [← inverse_two_cuts X 0 1 1 0 (1 / 2) (1 / 2) X_unit hd, X_cut, inv_one]

example : entryCut (entryCut X⁻¹ 0 1 (1 / 2)) 1 0 (1 / 2) = 1 := by
  have ha : 1 + (1 / 2) * X⁻¹ 1 0 ≠ 0 := by
    rw [X_inv]
    norm_num [L]
  have hd : denominator (1 + (1 / 2) * X⁻¹ 1 0) (1 + (1 / 2) * X⁻¹ 0 1)
      (X⁻¹ 1 1) (X⁻¹ 0 0) (1 / 2) (1 / 2) ≠ 0 := by
    rw [X_inv]
    norm_num [denominator, L]
  rw [← inverse_two_sequential X 0 1 1 0 (1 / 2) (1 / 2) X_unit ha hd, X_cut, inv_one]

-- Unit final demand in each sector and unit direct resource prices give initial
-- output and price exposures (2,2). Standalone savings total 3; joint savings 2.
example : jointGain (4 / 3) (4 / 3) (4 / 3) (4 / 3) (1 / 2) (1 / 2) 2 2 2 2 = 2 ∧
    (1 / 2 : ℝ) * 2 * 2 / (4 / 3) + (1 / 2 : ℝ) * 2 * 2 / (4 / 3) = 3 := by
  norm_num [jointGain, denominator]

-- Positivity of a denominator alone is not a certificate of nonnegative feedback.
example : 0 < denominator 1 1 1 (-1) 1 1 ∧
    jointGain 1 1 1 (-1) 1 1 1 4 2 1 > (1 : ℝ) * 1 * 2 + 1 * 4 * 1 := by
  norm_num [jointGain, denominator]
