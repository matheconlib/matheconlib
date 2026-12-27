/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quadratic interpolation on a normalized cell

The three nodes are `0`, `1/2`, and `1`. Their Lagrange weights sum to one and
have absolute sum at most `5/4` throughout the cell. Consequently a common bound
on the three node discrepancies from a scalar target controls interpolation error
by `5/4` times that bound. Bounds on those discrepancies are supplied hypotheses;
this certificate does not infer approximation rates from unverified regularity.
-/

@[expose] public section

namespace MathEconLib.Examples.Econometrics.MixedLogitInterpolation

/-- Quadratic interpolation in the power basis on the normalized cell. -/
def interpolate (y₀ yₘ y₁ u : ℝ) : ℝ :=
  y₀ + u * (4 * yₘ - 3 * y₀ - y₁) + u ^ 2 * (2 * y₀ - 4 * yₘ + 2 * y₁)

/-- Lagrange weight of the left endpoint. -/
def leftWeight (u : ℝ) : ℝ := (1 - u) * (1 - 2 * u)

/-- Lagrange weight of the midpoint. -/
def middleWeight (u : ℝ) : ℝ := 4 * u * (1 - u)

/-- Lagrange weight of the right endpoint. -/
def rightWeight (u : ℝ) : ℝ := u * (2 * u - 1)

@[simp] theorem interpolate_zero (y₀ yₘ y₁ : ℝ) : interpolate y₀ yₘ y₁ 0 = y₀ := by
  simp [interpolate]

@[simp] theorem interpolate_half (y₀ yₘ y₁ : ℝ) :
    interpolate y₀ yₘ y₁ (1 / 2) = yₘ := by
  unfold interpolate
  ring

@[simp] theorem interpolate_one (y₀ yₘ y₁ : ℝ) : interpolate y₀ yₘ y₁ 1 = y₁ := by
  unfold interpolate
  ring

/-- The power-basis formula equals the three-node Lagrange formula. -/
theorem lagrange_identity (y₀ yₘ y₁ u : ℝ) :
    interpolate y₀ yₘ y₁ u =
      leftWeight u * y₀ + middleWeight u * yₘ + rightWeight u * y₁ := by
  unfold interpolate leftWeight middleWeight rightWeight
  ring

/-- The weights reproduce constant functions. -/
theorem weights_sum (u : ℝ) : leftWeight u + middleWeight u + rightWeight u = 1 := by
  unfold leftWeight middleWeight rightWeight
  ring

/-- Sharp upper bound on the sum of the absolute Lagrange weights. -/
theorem abs_weights_le (u : ℝ) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) :
    |leftWeight u| + |middleWeight u| + |rightWeight u| ≤ 5 / 4 := by
  have hm : 0 ≤ middleWeight u := by
    unfold middleWeight
    exact mul_nonneg (mul_nonneg (by norm_num) hu₀) (sub_nonneg.mpr hu₁)
  rw [abs_of_nonneg hm]
  by_cases hhalf : u ≤ 1 / 2
  · have hl : 0 ≤ leftWeight u := by
      unfold leftWeight
      exact mul_nonneg (sub_nonneg.mpr hu₁) (by linarith)
    have hr : rightWeight u ≤ 0 := by
      unfold rightWeight
      exact mul_nonpos_of_nonneg_of_nonpos hu₀ (by linarith)
    rw [abs_of_nonneg hl, abs_of_nonpos hr]
    unfold leftWeight middleWeight rightWeight
    nlinarith [sq_nonneg (u - 1 / 4)]
  · have hl : leftWeight u ≤ 0 := by
      unfold leftWeight
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu₁) (by linarith)
    have hr : 0 ≤ rightWeight u := by
      unfold rightWeight
      exact mul_nonneg hu₀ (by linarith)
    rw [abs_of_nonpos hl, abs_of_nonneg hr]
    unfold leftWeight middleWeight rightWeight
    nlinarith [sq_nonneg (u - 3 / 4)]

/-- The weight bound is attained, so its uniform constant cannot be reduced. -/
theorem abs_weights_quarter :
    |leftWeight (1 / 4)| + |middleWeight (1 / 4)| + |rightWeight (1 / 4)| = 5 / 4 := by
  norm_num [leftWeight, middleWeight, rightWeight]

/-- A common bound on node discrepancies gives a uniform scalar interpolation error.
The target `y` may be the value of any function at the evaluation point `u`. -/
theorem interpolation_error (y₀ yₘ y₁ y u ε : ℝ)
    (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
    (h₀ : |y₀ - y| ≤ ε) (hₘ : |yₘ - y| ≤ ε) (h₁ : |y₁ - y| ≤ ε) :
    |interpolate y₀ yₘ y₁ u - y| ≤ (5 / 4) * ε := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans h₀
  have hid : interpolate y₀ yₘ y₁ u - y =
      (leftWeight u * (y₀ - y) + middleWeight u * (yₘ - y)) +
        rightWeight u * (y₁ - y) := by
    rw [lagrange_identity]
    unfold leftWeight middleWeight rightWeight
    ring
  rw [hid]
  calc
    _ ≤ |leftWeight u * (y₀ - y) + middleWeight u * (yₘ - y)| +
        |rightWeight u * (y₁ - y)| := abs_add_le _ _
    _ ≤ (|leftWeight u * (y₀ - y)| + |middleWeight u * (yₘ - y)|) +
        |rightWeight u * (y₁ - y)| := add_le_add (abs_add_le _ _) (le_refl _)
    _ = (|leftWeight u| * |y₀ - y| + |middleWeight u| * |yₘ - y|) +
        |rightWeight u| * |y₁ - y| := by simp only [abs_mul]
    _ ≤ (|leftWeight u| * ε + |middleWeight u| * ε) + |rightWeight u| * ε :=
      add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left h₀ (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hₘ (abs_nonneg _)))
        (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _))
    _ = (|leftWeight u| + |middleWeight u| + |rightWeight u|) * ε := by ring
    _ ≤ (5 / 4) * ε := mul_le_mul_of_nonneg_right (abs_weights_le u hu₀ hu₁) hε

end MathEconLib.Examples.Econometrics.MixedLogitInterpolation
