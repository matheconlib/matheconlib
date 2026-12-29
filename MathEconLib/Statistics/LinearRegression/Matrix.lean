/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import MathEconLib.Statistics.LinearRegression

import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Matrix least squares and Frisch–Waugh–Lovell

For finite real matrices, `Matrix.toEuclideanLin` turns the shared least-squares
predicate into the textbook normal equations. If the residualized target design
is injective, its Gram inverse gives the unique target coefficient vector.
An injective control design additionally admits the explicit Gram-inverse
formula for the residual maker.

The rank-free coefficient-set theorem is `LinearRegression.image_snd_leastSquaresCoeffs`.
The full-rank matrix formulation follows the [matrix FWL theorem in lean-econometrics](
https://github.com/kajitetsuya/lean-econometrics/blob/c6ca66fbf6e80dded9e7483e73a7a3b372ddd8cd/Econometrics/Estimation/FrischWaughLovell.lean#L159-L164)
by Tetsuya Kaji.
-/

@[expose] public section

open Matrix
open scoped Matrix

namespace MathEconLib.Statistics.LinearRegression

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
  [DecidableEq κ] [DecidableEq μ]

private theorem toEuclideanLin_transpose [DecidableEq ι] (X : Matrix ι κ ℝ) :
    Xᵀ.toEuclideanLin = X.toEuclideanLin.adjoint := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    X.toEuclideanLin_conjTranspose_eq_adjoint

omit [Fintype ι] in
private theorem toEuclideanLin_mul (X : Matrix ι κ ℝ) (Z : Matrix κ μ ℝ) :
    (X * Z).toEuclideanLin = X.toEuclideanLin.comp Z.toEuclideanLin := by
  apply LinearMap.ext
  intro b
  apply WithLp.ofLp_injective
  exact (Matrix.mulVec_mulVec b.ofLp X Z).symm

/-- The least-squares predicate for a real matrix is equivalent to the matrix normal equations.
No rank hypothesis is needed. -/
theorem isLeastSquaresCoeff_toEuclideanLin_iff (X : Matrix ι κ ℝ)
    (y : EuclideanSpace ℝ ι) (b : EuclideanSpace ℝ κ) :
    IsLeastSquaresCoeff X.toEuclideanLin y b ↔ Xᵀ *ᵥ (y.ofLp - X *ᵥ b.ofLp) = 0 := by
  classical
  rw [IsLeastSquaresCoeff, LinearMap.orthogonal_range, LinearMap.mem_ker,
    ← toEuclideanLin_transpose]
  exact WithLp.ext_iff 2

private theorem isUnit_det_gram (X : Matrix ι κ ℝ)
    (hX : Function.Injective X.toEuclideanLin) : IsUnit (Xᵀ * X).det := by
  classical
  have hGram : Function.Injective (Xᵀ * X).toEuclideanLin := by
    rw [toEuclideanLin_mul, toEuclideanLin_transpose, LinearMap.coe_comp]
    exact (X.toEuclideanLin.adjoint_comp_self_injective_iff).mpr hX
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro b b' hb
  exact WithLp.toLp_injective 2 (hGram (congrArg (WithLp.toLp 2) hb))

/-- A full-column-rank real design has exactly the coefficient given by its Gram inverse. -/
theorem leastSquaresCoeffs_toEuclideanLin_eq_singleton (X : Matrix ι κ ℝ)
    (hX : Function.Injective X.toEuclideanLin) (y : EuclideanSpace ℝ ι) :
    leastSquaresCoeffs X.toEuclideanLin y =
      {WithLp.toLp 2 ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y.ofLp))} := by
  have hGram := isUnit_det_gram X hX
  ext b
  change IsLeastSquaresCoeff X.toEuclideanLin y b ↔
    b = WithLp.toLp 2 ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y.ofLp))
  rw [isLeastSquaresCoeff_toEuclideanLin_iff, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
    sub_eq_zero]
  constructor
  · intro hb
    apply WithLp.ofLp_injective
    change b.ofLp = (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y.ofLp)
    rw [hb, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hGram, Matrix.one_mulVec]
  · rintro rfl
    change Xᵀ *ᵥ y.ofLp = (Xᵀ * X) *ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y.ofLp))
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hGram, Matrix.one_mulVec]

/-- The target matrix after orthogonally projecting its columns off the control range. -/
noncomputable def residualizedMatrix (C : Matrix ι μ ℝ) (X : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  Matrix.toEuclideanLin.symm
    ((residualMaker C.toEuclideanLin).toLinearMap.comp X.toEuclideanLin)

/-- The matrix of the residualized design acts by residualizing the target predictions. -/
@[simp]
theorem toEuclideanLin_residualizedMatrix (C : Matrix ι μ ℝ) (X : Matrix ι κ ℝ) :
    (residualizedMatrix C X).toEuclideanLin =
      (residualMaker C.toEuclideanLin).toLinearMap.comp X.toEuclideanLin :=
  LinearEquiv.apply_symm_apply _ _

/-- The target coefficients of all joint solutions form the singleton given by the residualized
Gram formula when the residualized target design is injective. The controls may be redundant. -/
theorem image_snd_leastSquaresCoeffs_toEuclideanLin_eq_singleton
    (C : Matrix ι μ ℝ) (X : Matrix ι κ ℝ)
    (hX : Function.Injective (residualizedMatrix C X).toEuclideanLin) (y : EuclideanSpace ℝ ι) :
    Prod.snd '' leastSquaresCoeffs (C.toEuclideanLin.coprod X.toEuclideanLin) y =
      {WithLp.toLp 2 (((residualizedMatrix C X)ᵀ * residualizedMatrix C X)⁻¹ *ᵥ
        ((residualizedMatrix C X)ᵀ *ᵥ (residualMaker C.toEuclideanLin y).ofLp))} := by
  rw [image_snd_leastSquaresCoeffs, ← toEuclideanLin_residualizedMatrix]
  exact leastSquaresCoeffs_toEuclideanLin_eq_singleton _ hX _

/-- For full column rank controls, the residual maker is the identity minus the usual
Gram-inverse projector onto the control range. -/
theorem residualMaker_toEuclideanLin_apply_of_injective [DecidableEq ι] (C : Matrix ι μ ℝ)
    (hC : Function.Injective C.toEuclideanLin) (y : EuclideanSpace ℝ ι) :
    residualMaker C.toEuclideanLin y =
      WithLp.toLp 2 ((1 - C * (Cᵀ * C)⁻¹ * Cᵀ) *ᵥ y.ofLp) := by
  obtain ⟨a, ha⟩ := exists_isLeastSquaresCoeff C.toEuclideanLin y
  have ha' : a ∈ leastSquaresCoeffs C.toEuclideanLin y := ha
  rw [leastSquaresCoeffs_toEuclideanLin_eq_singleton C hC, Set.mem_singleton_iff] at ha'
  have hfit := (isLeastSquaresCoeff_iff_fitted_eq_starProjection C.toEuclideanLin y a).mp ha
  rw [residualMaker, Submodule.starProjection_orthogonal_val, ← hfit, ha']
  apply WithLp.ofLp_injective
  change y.ofLp - C *ᵥ ((Cᵀ * C)⁻¹ *ᵥ (Cᵀ *ᵥ y.ofLp)) =
    (1 - C * (Cᵀ * C)⁻¹ * Cᵀ) *ᵥ y.ofLp
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

end MathEconLib.Statistics.LinearRegression
