/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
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

open BigOperators MathEconLib.Probability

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

private theorem expect_gradient (μ : FinDist K) (x : C → K → ℝ) (y : K → ℝ)
    (w v : FinDist C) :
    v.expect (gradient μ x y w) =
      2 * ∑ k, μ.pmf k * (barycenter w x k - y k) * barycenter v x k := by
  simp only [gradient, FinDist.expect_eq_sum, smul_eq_mul, Finset.mul_sum,
    barycenter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro c _
  ring

/-- Exact objective expansion along a feasible simplex segment. -/
theorem step_eq (μ : FinDist K) (x : C → K → ℝ) (y : K → ℝ)
    (w v : FinDist C) (s : unitInterval) :
    loss μ x y (FinDist.mixture s v w) - loss μ x y w =
      (s : ℝ) * (v.expect (gradient μ x y w) - w.expect (gradient μ x y w)) +
      (s : ℝ)^2 * distanceSq μ x v w := by
  rw [expect_gradient, expect_gradient]
  simp only [loss, distanceSq, barycenter, FinDist.expect_mixture, smul_eq_mul,
    ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Prediction distance is nonnegative even when rank masses vanish. -/
theorem distanceSq_nonneg (μ : FinDist K) (x : C → K → ℝ)
    (v w : FinDist C) : 0 ≤ distanceSq μ x v w :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (μ.nonneg k) (sq_nonneg _)

private theorem full_step (μ : FinDist K) (x : C → K → ℝ) (y : K → ℝ)
    (w v : FinDist C) :
    loss μ x y v - loss μ x y w =
      v.expect (gradient μ x y w) - w.expect (gradient μ x y w) +
      distanceSq μ x v w := by
  have h := step_eq μ x y w v 1
  simpa using h

/-- The first-order gap bounds loss improvement at any comparison weights. -/
theorem loss_gap_le (μ : FinDist K) (x : C → K → ℝ) (y : K → ℝ)
    (w v : FinDist C) :
    loss μ x y w - loss μ x y v ≤
      w.expect (gradient μ x y w) - v.expect (gradient μ x y w) := by
  have he := full_step μ x y w v
  have hn := distanceSq_nonneg μ x v w
  linarith

private theorem nonneg_slope (A B : ℝ)
    (h : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ s * A + s^2 * B) : 0 ≤ A := by
  by_contra hn
  have ha : A < 0 := lt_of_not_ge hn
  let d := |A| + |B| + 1
  have hd : 0 < d := by dsimp [d]; positivity
  have hAd : -A ≤ d := by dsimp [d]; linarith [neg_le_abs A, abs_nonneg B]
  have hBd : B ≤ d := by dsimp [d]; linarith [le_abs_self B, abs_nonneg A]
  let s := -A / (2 * d)
  have hs : 0 < s := div_pos (neg_pos.mpr ha) (by positivity)
  have hs1 : s ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * d)).mpr
    linarith
  have hsd : s * (2 * d) = -A := by
    dsimp [s]
    exact div_mul_cancel₀ _ (ne_of_gt (by positivity : 0 < 2 * d))
  have hb : s * B ≤ s * d := mul_le_mul_of_nonneg_left hBd hs.le
  have hh := h s hs.le hs1
  have hh' : 0 ≤ s * (A + s * B) := by nlinarith [hh]
  have hh'' : 0 ≤ A + s * B := nonneg_of_mul_nonneg_right hh' hs
  nlinarith [hsd]

/-- Every feasible direction has nonnegative first-order loss at an optimum. -/
theorem IsFit.expect_gradient_le (μ : FinDist K) (x : C → K → ℝ) (y : K → ℝ)
    {w : FinDist C} (hw : IsFit μ x y w) (v : FinDist C) :
    w.expect (gradient μ x y w) ≤ v.expect (gradient μ x y w) := by
  apply sub_nonneg.mp
  apply nonneg_slope _ (distanceSq μ x v w)
  intro s hs hs1
  have hh := hw (FinDist.mixture ⟨s, hs, hs1⟩ v w)
  have he := step_eq μ x y w v ⟨s, hs, hs1⟩
  dsimp only at he
  linarith

/-- Objective error controls prediction error relative to any global optimum. -/
theorem fit_distance_le (μ : FinDist K) (x : C → K → ℝ) (y : K → ℝ)
    (w v : FinDist C) (hv : IsFit μ x y v) :
    distanceSq μ x w v ≤ loss μ x y w - loss μ x y v := by
  have he := full_step μ x y v w
  have hg := hv.expect_gradient_le μ x y w
  linarith

/-- Pure-vertex inequalities are an exact global optimality certificate. -/
theorem isFit_iff_gradient_le (μ : FinDist K) (x : C → K → ℝ) (y : K → ℝ)
    (w : FinDist C) :
    IsFit μ x y w ↔ ∀ c, w.expect (gradient μ x y w) ≤ gradient μ x y w c := by
  classical
  constructor
  · intro hw c
    simpa only [FinDist.expect_pure] using hw.expect_gradient_le μ x y (FinDist.pure c)
  · intro h v
    have hg : w.expect (gradient μ x y w) ≤ v.expect (gradient μ x y w) := by
      calc
        _ = v.expect (fun _ ↦ w.expect (gradient μ x y w)) := (v.expect_const _).symm
        _ ≤ _ := v.expect_mono _ _ h
    have he := loss_gap_le μ x y w v
    linarith

end MathEconLib.Examples.Econometrics.SyntheticDiD.Quantile
