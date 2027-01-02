/-
Copyright (c) 2026 Victor H. Aguiar, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar, Bo Cowgill
-/
module

public import MathEconLibExamples.Econometrics.SyntheticDiD.Fit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Numerical optimality certificates for simplex least squares

The gradient certificate bounds the objective gap of a feasible candidate with a
profiled intercept. It also bounds squared weight error when ridge is positive.
The certificate is an exact real inequality; validating floating-point bounds is
a separate implementation obligation.
-/

@[expose] public section

open BigOperators MathEconLib.Probability MathEconLib.Statistics LinearRegression

namespace MathEconLib.Examples.Econometrics.SyntheticDiD

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Partial derivative of the objective with respect to a weight coordinate. -/
noncomputable def weightGradient (x : I → J → ℝ) (y : J → ℝ) (ridge : ℝ)
    (w : FinDist I) (a : ℝ) (i : I) : ℝ :=
  2 * ((∑ j, (a + w.expect (fun k ↦ x k j) - y j) * x i j) + ridge * w.pmf i)

open Profile

/-- At a centered residual, profiling the intercept preserves every weight derivative. -/
theorem partialDeriv_centered (x : I → J → ℝ) (y : J → ℝ) (ridge : ℝ) (w : FinDist I) (a : ℝ)
    (hcenter : ∑ j, (a + w.expect (fun i ↦ x i j) - y j) = 0) :
    SimplexLeastSquares.partialDeriv (fun i ↦ centered (x i)) (centered y)
      (fun _ ↦ 0) (fun _ ↦ ridge) w = weightGradient x y ridge w a := by
  have h := SimplexLeastSquares.partialDeriv_profile (constant J) (c := fun _ ↦ 0)
    (r := fun _ ↦ ridge) ((normal_iff x y w a).2 hcenter)
  unfold centered
  rw [h]
  funext i
  have he : inner ℝ (series y - w.expect (fun k ↦ series (x k)) - constant J a)
      (series (x i)) = -∑ j, (a + w.expect (fun k ↦ x k j) - y j) * x i j := by
    rw [PiLp.inner_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.inner_apply, PiLp.sub_apply, PiLp.sub_apply, expect_series]
    change (y j - _ - a) * x i j = _
    ring
  rw [he, weightGradient]
  ring

/-- Pairing the weight gradient with a displacement of simplex weights. -/
theorem gradient_pairing (x : I → J → ℝ) (y : J → ℝ) (ridge : ℝ)
    (w v : FinDist I) (a : ℝ) :
    w.expect (weightGradient x y ridge w a) - v.expect (weightGradient x y ridge w a) =
      2 * (∑ j, (a + w.expect (fun k ↦ x k j) - y j) *
        (w.expect (fun i ↦ x i j) - v.expect (fun i ↦ x i j))) +
      2 * ridge * ∑ i, w.pmf i * (w.pmf i - v.pmf i) := by
  rw [FinDist.expect_eq_sum, FinDist.expect_eq_sum, ← Finset.sum_sub_distrib]
  simp only [smul_eq_mul]
  have he (i : I) :
      w.pmf i * weightGradient x y ridge w a i -
        v.pmf i * weightGradient x y ridge w a i =
      2 * (∑ j, (a + w.expect (fun k ↦ x k j) - y j) *
        ((w.pmf i - v.pmf i) * x i j)) +
      2 * ridge * (w.pmf i * (w.pmf i - v.pmf i)) := by
    unfold weightGradient
    rw [show (∑ j, (a + w.expect (fun k ↦ x k j) - y j) *
        ((w.pmf i - v.pmf i) * x i j)) =
        (w.pmf i - v.pmf i) * ∑ j, (a + w.expect (fun k ↦ x k j) - y j) * x i j by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring]
    ring
  simp_rw [he]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_comm]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum, FinDist.expect_eq_sum, FinDist.expect_eq_sum]
  simp only [smul_eq_mul, sub_mul, Finset.sum_sub_distrib]

/-- The quadratic remainder is nonnegative after intercept stationarity. -/
theorem loss_gap_le_gradient (x : I → J → ℝ) (y : J → ℝ) (ridge : ℝ)
    (w : FinDist I) (a : ℝ)
    (hcenter : ∑ j, (a + w.expect (fun i ↦ x i j) - y j) = 0)
    (v : FinDist I) (b : ℝ) :
    loss x y ridge w a - loss x y ridge v b +
      ridge * ∑ i, (w.pmf i - v.pmf i)^2 ≤
      w.expect (weightGradient x y ridge w a) -
        v.expect (weightGradient x y ridge w a) := by
  have ha := (isLeastSquaresCoeff_iff_fitted_eq_starProjection (constant J) _ a).1
    ((normal_iff x y w a).2 hcenter)
  have h := SimplexLeastSquares.loss_sub_loss (x := fun i ↦ centered (x i)) (y := centered y)
    (c := fun _ ↦ 0) (r := fun _ ↦ ridge) w v
  rw [partialDeriv_centered x y ridge w a hcenter, ← Finset.mul_sum] at h
  simp_rw [sub_sq_comm (v.pmf _) (w.pmf _)] at h
  rw [loss_eq_add x y ridge w a, loss_eq_add x y ridge v b, ← ha, sub_self, norm_zero]
  linarith only [h, sq_nonneg ‖v.expect (fun i ↦ centered (x i)) -
    w.expect (fun i ↦ centered (x i))‖, sq_nonneg ‖(constant J).range.starProjection
      (series y - v.expect (fun i ↦ series (x i))) - constant J b‖]

/-- A lower bound on every gradient coordinate gives a computable gap certificate.
The extra ridge term measures squared weight distance from any competitor. -/
theorem loss_gap_le (x : I → J → ℝ) (y : J → ℝ) (ridge : ℝ)
    (w : FinDist I) (a : ℝ)
    (hcenter : ∑ j, (a + w.expect (fun i ↦ x i j) - y j) = 0)
    (v : FinDist I) (b L : ℝ) (hL : ∀ i, L ≤ weightGradient x y ridge w a i) :
    loss x y ridge w a - loss x y ridge v b +
      ridge * ∑ i, (w.pmf i - v.pmf i)^2 ≤
      w.expect (weightGradient x y ridge w a) - L := by
  have hbound : L ≤ v.expect (weightGradient x y ridge w a) := by
    rw [← v.expect_const L]
    exact v.expect_mono _ _ hL
  exact (loss_gap_le_gradient x y ridge w a hcenter v b).trans (sub_le_sub_left hbound _)

/-- A zero gradient-gap certificate proves global optimality for nonnegative ridge. -/
theorem isFit_of_gradient_bound (x : I → J → ℝ) (y : J → ℝ) {ridge : ℝ}
    (hr : 0 ≤ ridge) (w : FinDist I) (a L : ℝ)
    (hcenter : ∑ j, (a + w.expect (fun i ↦ x i j) - y j) = 0)
    (hL : ∀ i, L ≤ weightGradient x y ridge w a i)
    (hgap : w.expect (weightGradient x y ridge w a) ≤ L) : IsFit x y ridge w a := by
  intro v b
  have h := loss_gap_le x y ridge w a hcenter v b L hL
  have hn : 0 ≤ ridge * ∑ i, (w.pmf i - v.pmf i)^2 :=
    mul_nonneg hr (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

/-- Positive ridge turns an objective-gap certificate into a squared weight-error bound. -/
theorem weight_error_le (x : I → J → ℝ) (y : J → ℝ) {ridge : ℝ}
    (hr : 0 < ridge) (w : FinDist I) (a L : ℝ)
    (hcenter : ∑ j, (a + w.expect (fun i ↦ x i j) - y j) = 0)
    (hL : ∀ i, L ≤ weightGradient x y ridge w a i)
    {v : FinDist I} {b : ℝ} (hv : IsFit x y ridge v b) :
    (∑ i, (w.pmf i - v.pmf i)^2) ≤
      (w.expect (weightGradient x y ridge w a) - L) / ridge := by
  apply (le_div_iff₀ hr).mpr
  have h := loss_gap_le x y ridge w a hcenter v b L hL
  have hvw := hv w a
  nlinarith

end MathEconLib.Examples.Econometrics.SyntheticDiD
