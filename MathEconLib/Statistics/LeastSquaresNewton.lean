/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Statistics.LinearRegression
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Exact Newton certificates for linear least squares

For the objective `‖y - X b‖^2 / 2`, the directional gradient and Hessian
are represented by the native real inner product:
`-⟪y - X b, X v⟫` and `⟪X d, X v⟫`.
Solving this Hessian equation for an increment `d` gives an exact optimum
in one step from any starting coefficient. No inverse formula is assumed
or duplicated, and the design need not be injective.

The existing rank-free regression module supplies the normal-equation
semantics, projection-based existence and fitted-value uniqueness. We
derive the exact objective gap, the pointwise quadratic expansion, and a
certificate expressed in the *increment* rather than a new matrix solver.
If the design is injective the increment and optimum coefficient are unique.
A zero objective gap does not require a zero residual.

This is an exact linear-quadratic result, not a convergence theorem for
nonlinear Newton optimization or floating-point least squares.

The underlying rank-free regression API is Sven Benson and Bo Cowgill's
#1466, implementing the agreed design #1051; this is a downstream client
and does not replace that design's planned Gram-inverse specialization.
-/

@[expose] public section

open Submodule
open scoped InnerProductSpace

namespace MathEconLib.Statistics.LinearRegression

variable {B E : Type*} [AddCommGroup B] [Module ℝ B]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Half the squared residual norm. -/
noncomputable def halfSquaredLoss (X : B →ₗ[ℝ] E) (y : E) (b : B) : ℝ :=
  ‖y - X b‖ ^ 2 / 2

/-- The exact quadratic model of the objective, with no local approximation. -/
theorem halfSquaredLoss_add (X : B →ₗ[ℝ] E) (y : E) (b d : B) :
    halfSquaredLoss X y (b + d) =
      halfSquaredLoss X y b - ⟪y - X b, X d⟫_ℝ + ‖X d‖ ^ 2 / 2 := by
  have he : y - X (b + d) = (y - X b) - X d := by rw [map_add]; abel
  unfold halfSquaredLoss
  rw [he, norm_sub_sq_real]
  ring

/-- The Hessian equation for a Newton increment with the exact quadratic
model. It has a meaning even when the Hessian is singular. -/
def IsNewtonIncrement (X : B →ₗ[ℝ] E) (y : E) (b d : B) : Prop :=
  ∀ v : B, ⟪X d, X v⟫_ℝ = ⟪y - X b, X v⟫_ℝ

/-- Solving the Newton equation is equivalent to solving the native normal
equation at the *updated* coefficient. -/
theorem isNewtonIncrement_iff_isLeastSquaresCoeff
    (X : B →ₗ[ℝ] E) (y : E) (b d : B) :
    IsNewtonIncrement X y b d ↔ IsLeastSquaresCoeff X y (b + d) := by
  have he : y - X (b + d) = (y - X b) - X d := by rw [map_add]; abel
  rw [IsLeastSquaresCoeff, mem_orthogonal', he]
  constructor
  · intro h w hw
    obtain ⟨v, rfl⟩ := hw
    rw [inner_sub_left, h v, sub_self]
  · intro h v
    have hv := h (X v) (X.mem_range_self v)
    rw [inner_sub_left] at hv
    exact (sub_eq_zero.mp hv).symm

/-- Exact excess objective equals the squared difference of fitted values.
The residual norm of the optimum itself need not be zero. -/
theorem halfSquaredLoss_gap_of_isLeastSquaresCoeff
    (X : B →ₗ[ℝ] E) (y : E) (b bStar : B)
    (h : IsLeastSquaresCoeff X y bStar) :
    halfSquaredLoss X y b - halfSquaredLoss X y bStar = ‖X (b - bStar)‖ ^ 2 / 2 := by
  have hs : ∀ v ∈ X.range, ⟪y - X bStar, v⟫_ℝ = 0 := by
    simpa only [IsLeastSquaresCoeff, mem_orthogonal'] using h
  have horth : ⟪y - X bStar, X (b - bStar)⟫_ℝ = 0 :=
    hs _ (X.mem_range_self (b - bStar))
  have he : y - X b = (y - X bStar) - X (b - bStar) := by rw [map_sub]; abel
  unfold halfSquaredLoss
  rw [he, norm_sub_sq_real, horth]
  ring

/-- The fitted vector, not necessarily the coefficient, is determined by
zero excess objective. -/
theorem halfSquaredLoss_eq_iff_fitted_eq
    (X : B →ₗ[ℝ] E) (y : E) (b bStar : B)
    (h : IsLeastSquaresCoeff X y bStar) :
    halfSquaredLoss X y b = halfSquaredLoss X y bStar ↔ X b = X bStar := by
  have hg := halfSquaredLoss_gap_of_isLeastSquaresCoeff X y b bStar h
  constructor
  · intro he
    rw [he, sub_self] at hg
    have hs : ‖X (b - bStar)‖ ^ 2 = 0 := by linarith only [hg]
    have hn : ‖X (b - bStar)‖ = 0 := mul_self_eq_zero.mp (by simpa [pow_two] using hs)
    rw [norm_eq_zero, map_sub, sub_eq_zero] at hn
    exact hn
  · intro he
    unfold halfSquaredLoss
    rw [he]

/-- A successful Newton step spends exactly half its fitted-space squared
length, which is the entire available objective improvement. -/
theorem halfSquaredLoss_drop_of_newton
    (X : B →ₗ[ℝ] E) (y : E) (b d : B) (h : IsNewtonIncrement X y b d) :
    halfSquaredLoss X y b - halfSquaredLoss X y (b + d) = ‖X d‖ ^ 2 / 2 := by
  have hh := halfSquaredLoss_add X y b d
  rw [← h d, real_inner_self_eq_norm_sq] at hh
  linarith

/-- Any exact Newton increment is globally optimal after one step, from any
starting coefficient; every competing coefficient has a nonnegative exact gap. -/
theorem one_step_optimal (X : B →ₗ[ℝ] E) (y : E) (b d : B)
    (h : IsNewtonIncrement X y b d) (c : B) :
    halfSquaredLoss X y (b + d) ≤ halfSquaredLoss X y c := by
  have hs := (isNewtonIncrement_iff_isLeastSquaresCoeff X y b d).1 h
  have hg := halfSquaredLoss_gap_of_isLeastSquaresCoeff X y c (b + d) hs
  linarith [sq_nonneg ‖X (c - (b + d))‖]

/-- The design norm is a positive-definite quadratic form on coefficients
precisely when the design has no kernel. -/
theorem quadratic_positive_iff_injective (X : B →ₗ[ℝ] E) :
    (∀ d : B, d ≠ 0 → 0 < ‖X d‖ ^ 2) ↔ Function.Injective X := by
  constructor
  · intro h a b hab
    by_contra hne
    have hp := h (a - b) (sub_ne_zero.mpr hne)
    rw [map_sub, hab, sub_self, norm_zero] at hp
    norm_num at hp
  · intro h d hd
    have hn : X d ≠ 0 := by
      intro he
      apply hd
      apply h
      simpa using he
    exact pow_pos (norm_pos_iff.mpr hn) _

/-- If the normal equations are solvable, an exact increment exists from
every starting point. The projection instance is inherited from regression. -/
theorem exists_newtonIncrement (X : B →ₗ[ℝ] E) [X.range.HasOrthogonalProjection]
    (y : E) (b : B) : ∃ d, IsNewtonIncrement X y b d := by
  obtain ⟨bStar, hb⟩ := exists_isLeastSquaresCoeff X y
  refine ⟨bStar - b, (isNewtonIncrement_iff_isLeastSquaresCoeff X y b _).2 ?_⟩
  rw [show b + (bStar - b) = bStar by abel]
  exact hb

/-- Injectivity makes the Newton equation uniquely solvable whenever an
increment exists. No explicit inversion or rank convention is introduced. -/
theorem newtonIncrement_unique (X : B →ₗ[ℝ] E) (hinj : Function.Injective X)
    (y : E) (b d e : B) (hd : IsNewtonIncrement X y b d) (he : IsNewtonIncrement X y b e) :
    d = e := by
  have hfit := fitted_eq_of_isLeastSquaresCoeff
    ((isNewtonIncrement_iff_isLeastSquaresCoeff X y b d).1 hd)
    ((isNewtonIncrement_iff_isLeastSquaresCoeff X y b e).1 he)
  exact add_left_cancel (hinj hfit)

/-- A fixed linear weighting or stage map preserves the exact one-step
certificate. If weights vary with the coefficient, this theorem does not
apply: there is no fixed composed design. -/
theorem one_step_weighted_optimal {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (X : B →ₗ[ℝ] E) (R : E →ₗ[ℝ] F)
    (y : E) (b d c : B) (h : IsNewtonIncrement (R.comp X) (R y) b d) :
    ‖R (y - X (b + d))‖ ^ 2 / 2 ≤ ‖R (y - X c)‖ ^ 2 / 2 := by
  simpa only [halfSquaredLoss, LinearMap.comp_apply, map_sub] using
    one_step_optimal (R.comp X) (R y) b d h c

end MathEconLib.Statistics.LinearRegression
