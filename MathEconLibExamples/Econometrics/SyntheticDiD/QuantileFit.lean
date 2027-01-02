/-
Copyright (c) 2026 Victor H. Aguiar, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar, Bo Cowgill
-/
module

public import MathEconLib.Statistics.SimplexLeastSquares
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

/-!
# Distributional synthetic control on a finite rank grid

The no-intercept quantile least-squares objective of Gunsilius (2023),
*Distributional Synthetic Controls*, https://doi.org/10.3982/ECTA18260,
with arbitrary probability masses on a finite rank grid. Scaling each rank by the square root
of its mass gives ordinary least squares on the simplex, without a linear cost or ridge penalty.
This finite-grid optimization result imposes no causal identification or approximation guarantee.
-/

@[expose] public section

open BigOperators MathEconLib.Probability MathEconLib.Statistics

namespace MathEconLib.Examples.Econometrics.SyntheticDiD.Quantile

variable {C K : Type*} [Fintype C] [Fintype K]

/-- Weighted squared quantile error, with no intercept and simplex donor weights. -/
noncomputable def loss (μ : FinDist K) (x : C → K → ℝ) (y : K → ℝ)
    (w : FinDist C) : ℝ :=
  ∑ k, μ.pmf k * (w.expect (fun i ↦ x i k) - y k)^2

/-- Global optimality of the no-intercept quantile fit. -/
def IsFit (μ : FinDist K) (x : C → K → ℝ) (y : K → ℝ)
    (w : FinDist C) : Prop :=
  ∀ v : FinDist C, loss μ x y w ≤ loss μ x y v

/-- Scaling a quantile curve by square-root rank masses drops every zero-mass coordinate. -/
noncomputable def weightedCurve (μ : FinDist K) (z : K → ℝ) : EuclideanSpace ℝ K :=
  WithLp.toLp 2 (fun k ↦ Real.sqrt (μ.pmf k) * z k)

/-- Scaling each donor before averaging gives the scaled donor prediction. -/
theorem expect_weightedCurve_apply (μ : FinDist K) (x : C → K → ℝ) (w : FinDist C) (k : K) :
    w.expect (fun c ↦ weightedCurve μ (x c)) k =
      Real.sqrt (μ.pmf k) * w.expect (fun c ↦ x c k) := by
  let p : EuclideanSpace ℝ K →ₗ[ℝ] ℝ := EuclideanSpace.projₗ k
  change p (w.expect (fun c ↦ weightedCurve μ (x c))) = _
  simp only [FinDist.expect_eq_sum, map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  change w.pmf c * (Real.sqrt (μ.pmf k) * x c k) = _
  ring

/-- The quantile objective is the simplex least-squares loss on scaled curves. -/
theorem loss_eq_simplex (μ : FinDist K) (x : C → K → ℝ) (y : K → ℝ) (w : FinDist C) :
    loss μ x y w = SimplexLeastSquares.loss (fun c ↦ weightedCurve μ (x c))
      (weightedCurve μ y) (fun _ ↦ 0) (fun _ ↦ 0) w := by
  rw [SimplexLeastSquares.loss, norm_sub_rev, EuclideanSpace.real_norm_sq_eq]
  simp only [FinDist.expect_const, zero_mul, Finset.sum_const_zero, add_zero, PiLp.sub_apply,
    expect_weightedCurve_apply, loss]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change _ = (Real.sqrt (μ.pmf k) * _ - Real.sqrt (μ.pmf k) * y k) ^ 2
  rw [← mul_sub, mul_pow, Real.sq_sqrt (μ.nonneg k)]

/-- A quantile fit minimizes unpenalized simplex least squares on scaled curves. -/
theorem isFit_iff_simplex (μ : FinDist K) (x : C → K → ℝ) (y : K → ℝ) (w : FinDist C) :
    IsFit μ x y w ↔ ∀ v : FinDist C,
      SimplexLeastSquares.loss (fun c ↦ weightedCurve μ (x c)) (weightedCurve μ y)
        (fun _ ↦ 0) (fun _ ↦ 0) w ≤
      SimplexLeastSquares.loss (fun c ↦ weightedCurve μ (x c)) (weightedCurve μ y)
        (fun _ ↦ 0) (fun _ ↦ 0) v := by
  simp only [IsFit, loss_eq_simplex]

/-- A finite-grid quantile fit exists whenever there is a donor. -/
theorem exists_fit [Nonempty C] [Nonempty K]
    (μ : FinDist K) (x : C → K → ℝ) (y : K → ℝ) :
    ∃ w : FinDist C, IsFit μ x y w := by
  simp only [isFit_iff_simplex]
  exact SimplexLeastSquares.exists_forall_loss_le _ _ _ _

end MathEconLib.Examples.Econometrics.SyntheticDiD.Quantile
