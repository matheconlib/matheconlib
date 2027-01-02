/-
Copyright (c) 2026 Victor H. Aguiar, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar, Bo Cowgill
-/
module

public import MathEconLibExamples.Econometrics.SyntheticDiD.QuantileFit
public import MathEconLibExamples.Econometrics.SyntheticDiD.QuantilePanel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact optimality certificates for finite-grid quantile least squares

These solver-independent identities concern the unregularized, no-intercept
simplex objective. They impose no distributional identification assumptions.
-/

@[expose] public section

open BigOperators MathEconLib.Probability MathEconLib.Statistics

namespace MathEconLib.Examples.Econometrics.SyntheticDiD.Quantile

variable {C K : Type*} [Fintype C] [Fintype K]

/-- The coordinate gradient of the finite-grid loss. -/
noncomputable def gradient (μ : FinDist K) (x : C → K → ℝ) (y : K → ℝ)
    (w : FinDist C) (c : C) : ℝ :=
  2 * ∑ k, μ.pmf k * (barycenter w x k - y k) * x c k

/-- Squared distance between two donor predictions on the rank grid. -/
noncomputable def distanceSq (μ : FinDist K) (x : C → K → ℝ)
    (v w : FinDist C) : ℝ :=
  ∑ k, μ.pmf k * (barycenter v x k - barycenter w x k)^2

/-- The coordinate gradient is the partial derivative of the scaled least-squares loss. -/
theorem gradient_eq_partialDeriv (μ : FinDist K) (x : C → K → ℝ) (y : K → ℝ) (w : FinDist C) :
    gradient μ x y w = SimplexLeastSquares.partialDeriv (fun c ↦ weightedCurve μ (x c))
      (weightedCurve μ y) (fun _ ↦ 0) (fun _ ↦ 0) w := by
  funext c
  rw [gradient, SimplexLeastSquares.partialDeriv, zero_mul, mul_zero, add_zero, zero_sub,
    ← mul_neg, PiLp.inner_apply, ← Finset.sum_neg_distrib]
  refine congrArg (2 * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [Real.inner_apply, PiLp.sub_apply, expect_weightedCurve_apply]
  simp only [weightedCurve, PiLp.toLp_apply, barycenter]
  rw [← mul_sub, mul_mul_mul_comm, ← sq, Real.sq_sqrt (μ.nonneg k)]
  ring

/-- Weighted prediction distance is Euclidean distance between the scaled predictions, squared. -/
theorem distanceSq_eq_norm_sq (μ : FinDist K) (x : C → K → ℝ) (v w : FinDist C) :
    distanceSq μ x v w =
      ‖v.expect (fun c ↦ weightedCurve μ (x c)) -
        w.expect (fun c ↦ weightedCurve μ (x c))‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [distanceSq, barycenter, PiLp.sub_apply, expect_weightedCurve_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mul_sub, mul_pow, Real.sq_sqrt (μ.nonneg k)]

private theorem full_step (μ : FinDist K) (x : C → K → ℝ) (y : K → ℝ)
    (w v : FinDist C) :
    loss μ x y v - loss μ x y w =
      v.expect (gradient μ x y w) - w.expect (gradient μ x y w) +
      distanceSq μ x v w := by
  simp only [loss_eq_simplex, gradient_eq_partialDeriv, distanceSq_eq_norm_sq,
    SimplexLeastSquares.loss_sub_loss, zero_mul, Finset.sum_const_zero, add_zero]

/-- Exact objective expansion along a feasible simplex segment. -/
theorem step_eq (μ : FinDist K) (x : C → K → ℝ) (y : K → ℝ)
    (w v : FinDist C) (s : unitInterval) :
    loss μ x y (FinDist.mixture s v w) - loss μ x y w =
      (s : ℝ) * (v.expect (gradient μ x y w) - w.expect (gradient μ x y w)) +
      (s : ℝ)^2 * distanceSq μ x v w := by
  have hd : distanceSq μ x (FinDist.mixture s v w) w = (s : ℝ)^2 * distanceSq μ x v w := by
    simp only [distanceSq, barycenter, FinDist.expect_mixture, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [full_step, FinDist.expect_mixture, smul_eq_mul, smul_eq_mul, hd]
  ring

/-- Prediction distance is nonnegative even when rank masses vanish. -/
theorem distanceSq_nonneg (μ : FinDist K) (x : C → K → ℝ)
    (v w : FinDist C) : 0 ≤ distanceSq μ x v w :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (μ.nonneg k) (sq_nonneg _)

/-- The first-order gap bounds loss improvement at any comparison weights. -/
theorem loss_gap_le (μ : FinDist K) (x : C → K → ℝ) (y : K → ℝ)
    (w v : FinDist C) :
    loss μ x y w - loss μ x y v ≤
      w.expect (gradient μ x y w) - v.expect (gradient μ x y w) := by
  have he := full_step μ x y w v
  have hn := distanceSq_nonneg μ x v w
  linarith

/-- Pure-vertex inequalities are an exact global optimality certificate. -/
theorem isFit_iff_gradient_le (μ : FinDist K) (x : C → K → ℝ) (y : K → ℝ)
    (w : FinDist C) :
    IsFit μ x y w ↔ ∀ c, w.expect (gradient μ x y w) ≤ gradient μ x y w c := by
  rw [isFit_iff_simplex, gradient_eq_partialDeriv]
  exact SimplexLeastSquares.forall_loss_le_iff fun _ ↦ le_rfl

/-- Every feasible direction has nonnegative first-order loss at an optimum. -/
theorem IsFit.expect_gradient_le (μ : FinDist K) (x : C → K → ℝ) (y : K → ℝ)
    {w : FinDist C} (hw : IsFit μ x y w) (v : FinDist C) :
    w.expect (gradient μ x y w) ≤ v.expect (gradient μ x y w) := by
  have h := v.expect_mono (fun _ ↦ w.expect (gradient μ x y w)) _
    ((isFit_iff_gradient_le μ x y w).mp hw)
  rwa [FinDist.expect_const] at h

/-- Objective error controls prediction error relative to any global optimum. -/
theorem fit_distance_le (μ : FinDist K) (x : C → K → ℝ) (y : K → ℝ)
    (w v : FinDist C) (hv : IsFit μ x y v) :
    distanceSq μ x w v ≤ loss μ x y w - loss μ x y v := by
  rw [distanceSq_eq_norm_sq, loss_eq_simplex, loss_eq_simplex]
  simpa only [zero_mul, Finset.sum_const_zero, add_zero] using
    SimplexLeastSquares.sq_dist_le ((isFit_iff_simplex μ x y v).mp hv) w

end MathEconLib.Examples.Econometrics.SyntheticDiD.Quantile
