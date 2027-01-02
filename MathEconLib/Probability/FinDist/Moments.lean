/-
Copyright (c) 2026 Sven Hardy Benson, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson, Bo Cowgill
-/
module

public import MathEconLib.Probability.FinDist.Expect
public import MathEconLib.Probability.FinDist.SquaredDistance
import Mathlib.Tactic.Ring

/-!
# Scalar moments of finite distributions

The covariance of two real-valued functions is their expected product minus the product
of their expectations. It is symmetric and linear in each function. Variance is the
covariance of a function with itself, equivalently the expected squared deviation
from its mean.

## Main definitions

* `FinDist.expectLinearMap` gives expectation as a linear map.
* `FinDist.covariance` gives covariance as a linear map in its second function.
* `FinDist.variance` gives the variance of a real-valued function.

## Main statements

* `FinDist.covariance_comm` proves symmetry.
* `FinDist.variance_eq_expect_sq_sub_expect` expresses variance as the expected squared deviation.
* `FinDist.variance_nonneg` proves that variance is nonnegative.
-/

@[expose] public section

namespace MathEconLib.Probability.FinDist

variable {α : Type*} [Fintype α] (d : FinDist α)

/-- Expectation under a finite law as a linear functional on real-valued functions. -/
noncomputable def expectLinearMap : (α → ℝ) →ₗ[ℝ] ℝ where
  toFun := d.expect
  map_add' := d.expect_add
  map_smul' := d.expect_smul

/-- Evaluating the expectation functional gives the expected value. -/
@[simp]
lemma expectLinearMap_apply (x : α → ℝ) : d.expectLinearMap x = d.expect x := rfl

/-- Covariance with a fixed real-valued function, as a linear functional on the second function. -/
noncomputable def covariance (x : α → ℝ) : (α → ℝ) →ₗ[ℝ] ℝ where
  toFun y := d.expect (x * y) - d.expect x * d.expect y
  map_add' y z := by
    rw [mul_add, d.expect_add, d.expect_add]
    ring
  map_smul' a y := by
    rw [mul_smul_comm, d.expect_smul, d.expect_smul]
    simp only [RingHom.id_apply, smul_eq_mul]
    ring

/-- Covariance is the expected product minus the product of the expectations. -/
lemma covariance_apply (x y : α → ℝ) :
    d.covariance x y = d.expect (x * y) - d.expect x * d.expect y := rfl

/-- Covariance is symmetric in its two arguments. -/
lemma covariance_comm (x y : α → ℝ) : d.covariance x y = d.covariance y x := by
  rw [d.covariance_apply, d.covariance_apply, mul_comm x y, mul_comm (d.expect x)]

/-- The variance of a real-valued function is its covariance with itself. -/
noncomputable def variance (x : α → ℝ) : ℝ := d.covariance x x

/-- Variance is the expected squared deviation from the mean. -/
lemma variance_eq_expect_sq_sub_expect (x : α → ℝ) :
    d.variance x = d.expect (fun a ↦ (x a - d.expect x) ^ 2) := by
  have hsquare : (fun a ↦ (x a - d.expect x) ^ 2) =
      x * x - (2 * d.expect x) • x + (fun _ ↦ (d.expect x) ^ 2) := by
    funext a
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [variance, d.covariance_apply, hsquare]
  change _ = d.expectLinearMap _
  rw [map_add, map_sub, map_smul, smul_eq_mul]
  simp only [expectLinearMap_apply, expect_const]
  ring

/-- The variance of a real-valued function is nonnegative. -/
lemma variance_nonneg (x : α → ℝ) : 0 ≤ d.variance x := by
  rw [d.variance_eq_expect_sq_sub_expect]
  exact d.expect_nonneg _ fun _ ↦ sq_nonneg _

/-- A payoff has zero variance exactly when it is equal to its mean on the support. -/
lemma variance_eq_zero_iff (x : α → ℝ) :
    d.variance x = 0 ↔ ∀ a ∈ d.support, x a = d.expect x := by
  rw [d.variance_eq_expect_sq_sub_expect]
  simpa only [Real.norm_eq_abs, sq_abs] using
    d.expect_norm_sub_sq_eq_zero_iff x (fun _ ↦ d.expect x)

end MathEconLib.Probability.FinDist
