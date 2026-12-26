/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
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

open BigOperators MathEconLib.Probability

namespace MathEconLib.Examples.Econometrics.SyntheticDiD

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Partial derivative of the objective with respect to a weight coordinate. -/
noncomputable def weightGradient (x : I → J → ℝ) (y : J → ℝ) (ridge : ℝ)
    (w : FinDist I) (a : ℝ) (i : I) : ℝ :=
  2 * ((∑ j, (a + w.expect (fun k ↦ x k j) - y j) * x i j) + ridge * w.pmf i)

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
  rw [gradient_pairing]
  have he : (∑ j, (a + w.expect (fun i ↦ x i j) - y j)^2) -
      (∑ j, (b + v.expect (fun i ↦ x i j) - y j)^2) ≤
      2 * ∑ j, (a + w.expect (fun i ↦ x i j) - y j) *
        (w.expect (fun i ↦ x i j) - v.expect (fun i ↦ x i j)) := by
    have hh : ∑ j, ((a + w.expect (fun i ↦ x i j) - y j)^2 -
        (b + v.expect (fun i ↦ x i j) - y j)^2) ≤
        ∑ j, (2 * (a + w.expect (fun i ↦ x i j) - y j) *
          (w.expect (fun i ↦ x i j) - v.expect (fun i ↦ x i j)) +
          (2 * (a - b)) * (a + w.expect (fun i ↦ x i j) - y j)) := by
      apply Finset.sum_le_sum
      intro j _
      nlinarith [sq_nonneg ((a + w.expect (fun i ↦ x i j) - y j) -
        (b + v.expect (fun i ↦ x i j) - y j))]
    simpa only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum, hcenter, mul_zero, add_zero] using hh
  have hp : (∑ i, (w.pmf i)^2) - (∑ i, (v.pmf i)^2) +
      (∑ i, (w.pmf i - v.pmf i)^2) =
      2 * ∑ i, w.pmf i * (w.pmf i - v.pmf i) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  unfold loss
  have hpr := congrArg (fun z : ℝ ↦ ridge * z) hp
  nlinarith [hpr]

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
