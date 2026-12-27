/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.SyntheticDiD.QuantilePanel
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transferring pre-period agreement to a post-period prediction

A common approximate affine representation of a scalar post target by the
pre-period donor vectors transfers weighted pre-period agreement to post-period
agreement. The representation is a substantive assumption, not a consequence of
fitting pre-period quantiles. Zero rank masses are allowed.
-/

@[expose] public section

open BigOperators MathEconLib.Probability

namespace MathEconLib.Examples.Econometrics.SyntheticDiD.Quantile

variable {C K : Type*} [Fintype C] [Fintype K]

/-- Weighted Cauchy--Schwarz, including coordinates of zero mass. -/
theorem abs_weighted_sum_mul_le (μ : FinDist K) (b d : K → ℝ) :
    |∑ k, μ.pmf k * b k * d k| ≤
      Real.sqrt (∑ k, μ.pmf k * (b k) ^ 2) *
      Real.sqrt (∑ k, μ.pmf k * (d k) ^ 2) := by
  have hp (k : K) :
      Real.sqrt (μ.pmf k) * |b k| * (Real.sqrt (μ.pmf k) * |d k|) =
        |μ.pmf k * b k * d k| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (μ.nonneg k)]
    calc
      _ = (Real.sqrt (μ.pmf k)) ^ 2 * |b k| * |d k| := by ring
      _ = _ := by rw [Real.sq_sqrt (μ.nonneg k)]
  have hb (k : K) : (Real.sqrt (μ.pmf k) * |b k|) ^ 2 = μ.pmf k * (b k) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (μ.nonneg k), sq_abs]
  have hd (k : K) : (Real.sqrt (μ.pmf k) * |d k|) ^ 2 = μ.pmf k * (d k) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (μ.nonneg k), sq_abs]
  calc
    _ ≤ ∑ k, |μ.pmf k * b k * d k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      simpa only [hp, hb, hd] using
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
          (fun k ↦ Real.sqrt (μ.pmf k) * |b k|)
          (fun k ↦ Real.sqrt (μ.pmf k) * |d k|)

private theorem expect_affine (μ : FinDist K) (w : FinDist C)
    (x : C → K → ℝ) (a : ℝ) (b : K → ℝ) :
    w.expect (fun c ↦ a + ∑ k, μ.pmf k * b k * x c k) =
      a + ∑ k, μ.pmf k * b k * barycenter w x k := by
  rw [w.expect_const_add]
  congr 1
  simp only [FinDist.expect, barycenter, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro c _
  ring

/-- A uniform approximate affine representation transfers weighted agreement in
pre-period vectors to agreement in one scalar post-period target. -/
theorem prediction_transport_bound (μ : FinDist K) (w v : FinDist C)
    (x : C → K → ℝ) (z : C → ℝ) (a : ℝ) (b : K → ℝ) (ρ : ℝ)
    (happrox : ∀ c, |z c - (a + ∑ k, μ.pmf k * b k * x c k)| ≤ ρ) :
    |w.expect z - v.expect z| ≤ 2 * ρ +
      Real.sqrt (∑ k, μ.pmf k * (b k) ^ 2) *
      Real.sqrt (∑ k, μ.pmf k * (barycenter w x k - barycenter v x k) ^ 2) := by
  let f : C → ℝ := fun c ↦ a + ∑ k, μ.pmf k * b k * x c k
  have hw := w.abs_expect_sub_le_of_forall z f happrox
  have hv := v.abs_expect_sub_le_of_forall z f happrox
  have he : w.expect f - v.expect f =
      ∑ k, μ.pmf k * b k * (barycenter w x k - barycenter v x k) := by
    change w.expect (fun c ↦ a + ∑ k, μ.pmf k * b k * x c k) -
      v.expect (fun c ↦ a + ∑ k, μ.pmf k * b k * x c k) = _
    rw [expect_affine μ w x a b, expect_affine μ v x a b]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have hc := abs_weighted_sum_mul_le μ b
    (fun k ↦ barycenter w x k - barycenter v x k)
  rw [← he] at hc
  have ht := abs_add_le (w.expect z - w.expect f)
    (w.expect f - v.expect f + (v.expect f - v.expect z))
  have hu := abs_add_le (w.expect f - v.expect f) (v.expect f - v.expect z)
  rw [abs_sub_comm (v.expect f) (v.expect z)] at hu
  have hid : w.expect z - w.expect f +
      (w.expect f - v.expect f + (v.expect f - v.expect z)) =
      w.expect z - v.expect z := by ring
  rw [hid] at ht
  linarith

/-- Exact affine representation and zero weighted pre-period error identify the
same scalar post prediction, even when some coordinates have zero mass. -/
theorem prediction_eq_of_affine_of_error_eq_zero (μ : FinDist K) (w v : FinDist C)
    (x : C → K → ℝ) (z : C → ℝ) (a : ℝ) (b : K → ℝ)
    (haffine : ∀ c, z c = a + ∑ k, μ.pmf k * b k * x c k)
    (herror : (∑ k, μ.pmf k * (barycenter w x k - barycenter v x k) ^ 2) = 0) :
    w.expect z = v.expect z := by
  have h := prediction_transport_bound μ w v x z a b 0 (by simp [haffine])
  rw [herror, Real.sqrt_zero, mul_zero, mul_zero, add_zero] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

end MathEconLib.Examples.Econometrics.SyntheticDiD.Quantile
