/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.SyntheticDiD.QuantileCertificate
import Mathlib.Tactic.Ring

/-!
# Residual Gram formulas for quantile fitting

The donor Gram matrix can be precomputed when there are few donors. These
identities recover the loss, gradient comparisons, gap, and vertex curvature
from that matrix without an invertibility or positive-rank-mass assumption.
-/

@[expose] public section
open BigOperators MathEconLib.Probability

namespace MathEconLib.Examples.Econometrics.SyntheticDiD.Quantile

variable {C K : Type*} [Fintype C] [Fintype K]

/-- Gram matrix of donor residuals relative to the target curve. -/
noncomputable def residualGram (μ : FinDist K) (x : C → K → ℝ) (y : K → ℝ)
    (c d : C) : ℝ :=
  ∑ k, μ.pmf k * (x c k - y k) * (x d k - y k)

private theorem expect_sum (w : FinDist C) (f : C → K → ℝ) :
    w.expect (fun c ↦ ∑ k, f c k) = ∑ k, w.expect (fun c ↦ f c k) := by
  simp only [FinDist.expect, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem expect_mul_left (w : FinDist C) (a : ℝ) (f : C → ℝ) :
    w.expect (fun c ↦ a * f c) = a * w.expect f := by
  simp only [FinDist.expect, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  ring

private theorem expect_mul_right (w : FinDist C) (f : C → ℝ) (a : ℝ) :
    w.expect (fun c ↦ f c * a) = w.expect f * a := by
  simp only [FinDist.expect, smul_eq_mul, Finset.sum_mul, mul_assoc]

/-- One matrix-vector product is the residual inner product with a donor. -/
theorem expect_residualGram (μ : FinDist K) (x : C → K → ℝ) (y : K → ℝ)
    (w : FinDist C) (c : C) :
    w.expect (residualGram μ x y c) =
      ∑ k, μ.pmf k * (x c k - y k) * (barycenter w x k - y k) := by
  unfold residualGram
  rw [expect_sum]
  simp only [expect_mul_left, expect_sub', FinDist.expect_const, barycenter]

/-- The simplex loss is the quadratic form of the residual Gram matrix. -/
theorem loss_eq_residualGram (μ : FinDist K) (x : C → K → ℝ) (y : K → ℝ)
    (w : FinDist C) :
    loss μ x y w = w.expect (fun c ↦ w.expect (residualGram μ x y c)) := by
  simp only [expect_residualGram, expect_sum, expect_mul_right, expect_mul_left,
    expect_sub', FinDist.expect_const, loss, barycenter]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Gradient comparisons require only the residual Gram matrix-vector product. -/
theorem gradient_sub_eq_residualGram (μ : FinDist K) (x : C → K → ℝ) (y : K → ℝ)
    (w : FinDist C) (c d : C) :
    gradient μ x y w c - gradient μ x y w d =
      2 * (w.expect (residualGram μ x y c) - w.expect (residualGram μ x y d)) := by
  simp only [gradient, expect_residualGram, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The minimum-gradient gap is twice the quadratic form minus its best row. -/
theorem gap_eq_residualGram [Nonempty C]
    (μ : FinDist K) (x : C → K → ℝ) (y : K → ℝ) (w : FinDist C) :
    gap μ x y w = 2 * (loss μ x y w -
      w.expect (residualGram μ x y (best μ x y w))) := by
  unfold gap
  rw [← w.expect_const (gradient μ x y w (best μ x y w)), ← expect_sub']
  simp_rw [gradient_sub_eq_residualGram]
  rw [expect_mul_left, expect_sub', FinDist.expect_const, ← loss_eq_residualGram]

/-- Curvature toward a pure donor is the corresponding residual Gram distance. -/
theorem distanceSq_pure_eq_residualGram [DecidableEq C]
    (μ : FinDist K) (x : C → K → ℝ) (y : K → ℝ) (w : FinDist C) (c : C) :
    distanceSq μ x (FinDist.pure c) w = residualGram μ x y c c -
      2 * w.expect (residualGram μ x y c) + loss μ x y w := by
  simp only [distanceSq, residualGram, expect_residualGram, barycenter,
    FinDist.expect_pure, loss, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

end MathEconLib.Examples.Econometrics.SyntheticDiD.Quantile
