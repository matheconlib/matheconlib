/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-!
# Finite logit curvature

Positive weights, slopes and probabilities with positive remaining mass imply
positive definite demand and within-firm price response blocks. The result
concerns invertibility of the linear systems used for local derivatives.

The application follows the [PyBLP finite-draw specification](https://pyblp.readthedocs.io/en/stable/_notebooks/tutorial/petrin.html)
inspired by Amil Petrin (2002), [Quantifying the Benefits of New Products: The Case of the Minivan](https://doi.org/10.1086/340779),
*Journal of Political Economy* 110(4), 705–729. The results here cover the
calculus for that specification. Welfare counterfactuals are outside the scope.
-/

@[expose] public section

namespace MathEconLib.Examples.Econometrics.PetrinCurvature
open Matrix
open scoped BigOperators
variable {I J : Type*} [Fintype J] [DecidableEq J]

/-- One finite logit row, restricted to any product set. The probability
remaining outside this set includes the outside good and omitted products. -/
noncomputable def row (q : J → ℝ) : Matrix J J ℝ := diagonal q - vecMulVec q q

omit [DecidableEq J] in
/-- The strict variance inequality needs only positive product probabilities
and strictly positive remaining mass. Normalization to exactly one is not needed. -/
theorem strict_variance (q x : J → ℝ) (hq : ∀ j, 0 < q j)
    (hout : (∑ j, q j) < 1) (hx : x ≠ 0) :
    0 < (∑ j, q j * (x j)^2) - (∑ j, q j * x j)^2 := by
  let mu := ∑ j, q j * x j
  have heq : (∑ j, q j * (x j - mu)^2) =
      (∑ j, q j * (x j)^2) - 2 * mu * mu + mu^2 * (∑ j, q j) := by
    calc
      _ = ∑ j, (q j * (x j)^2 - 2 * mu * (q j * x j) + mu^2 * q j) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum]
  have hv : 0 ≤ ∑ j, q j * (x j - mu)^2 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hq j).le (sq_nonneg _)
  by_cases hm : mu = 0
  · have hex : ∃ j, x j ≠ 0 := by
      by_contra! h
      apply hx
      funext j
      exact h j
    obtain ⟨j, hj⟩ := hex
    have hp : 0 < ∑ k, q k * (x k)^2 :=
      Finset.sum_pos' (fun k _ => mul_nonneg (hq k).le (sq_nonneg _))
        ⟨j, Finset.mem_univ j, mul_pos (hq j) (sq_pos_of_ne_zero hj)⟩
    change 0 < (∑ j, q j * (x j)^2) - mu^2
    simpa only [hm, zero_pow (by decide : 2 ≠ 0), sub_zero] using hp
  · have hp := mul_pos (sub_pos.mpr hout) (sq_pos_of_ne_zero hm)
    change 0 < (∑ j, q j * (x j)^2) - mu^2
    nlinarith

/-- Exact quadratic form of a logit row. -/
theorem row_quadratic (q x : J → ℝ) :
    x ⬝ᵥ (row q *ᵥ x) = (∑ j, q j * (x j)^2) - (∑ j, q j * x j)^2 := by
  have hv (j : J) : (row q *ᵥ x) j = q j * x j - q j * (q ⬝ᵥ x) := by
    simp only [row, sub_mulVec, Pi.sub_apply, mulVec_diagonal]
    simp only [mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum, mul_assoc]
  simp only [dotProduct, hv]
  calc
    _ = ∑ j, (q j * (x j)^2 - (q ⬝ᵥ x) * (q j * x j)) := by
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [dotProduct]
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      dsimp only [dotProduct]
      ring

/-- A finite logit row is positive definite with positive outside mass. -/
theorem row_posDef (q : J → ℝ) (hq : ∀ j, 0 < q j) (hout : (∑ j, q j) < 1) :
    (row q).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · change (row q)ᴴ = row q
    ext j k
    by_cases h : j = k
    · subst k
      simp [row, conjTranspose_apply, diagonal, vecMulVec]
    · simp [row, conjTranspose_apply, diagonal, vecMulVec, h, Ne.symm h, mul_comm]
  · intro x hx
    simpa only [star_trivial, row_quadratic] using strict_variance q x hq hout hx

variable [Fintype I] [Nonempty I]

/-- The same kernel gives aggregate share curvature (a_i=1) and a firm's
pricing block (a_i is its positive draw-specific price sensitivity). -/
noncomputable def curvature (w a : I → ℝ) (q : I → J → ℝ) : Matrix J J ℝ :=
  ∑ i, (w i * a i) • row (q i)

omit [Nonempty I] [Fintype J] in
/-- Entry form matches the derivative kernel used in demand and pricing. -/
theorem curvature_entry (w a : I → ℝ) (q : I → J → ℝ) (j k : J) :
    curvature w a q j k =
      ∑ i, w i * a i * q i j * ((if j = k then 1 else 0) - q i k) := by
  simp only [curvature, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, row,
    Matrix.sub_apply, diagonal_apply, vecMulVec_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : j = k <;> simp [h] <;> ring

/-- Positive weights, slopes, product probabilities and remaining mass give
strict positive definiteness, without assuming an inverse or a solution. -/
theorem curvature_posDef (w a : I → ℝ) (q : I → J → ℝ)
    (hw : ∀ i, 0 < w i) (ha : ∀ i, 0 < a i)
    (hq : ∀ i j, 0 < q i j) (hout : ∀ i, (∑ j, q i j) < 1) :
    (curvature w a q).PosDef := by
  exact Matrix.posDef_sum Finset.univ_nonempty fun i _ =>
    (row_posDef (q i) (hq i) (hout i)).smul (mul_pos (hw i) (ha i))

/-- Actual matrix invertibility follows from the primitive positivity conditions. -/
theorem curvature_isUnit (w a : I → ℝ) (q : I → J → ℝ)
    (hw : ∀ i, 0 < w i) (ha : ∀ i, 0 < a i)
    (hq : ∀ i j, 0 < q i j) (hout : ∀ i, (∑ j, q i j) < 1) :
    IsUnit (curvature w a q) :=
  (curvature_posDef w a q hw ha hq hout).isUnit

/-- Thus each finite demand/pricing linear system has at most one solution. -/
theorem curvature_injective (w a : I → ℝ) (q : I → J → ℝ)
    (hw : ∀ i, 0 < w i) (ha : ∀ i, 0 < a i)
    (hq : ∀ i j, 0 < q i j) (hout : ∀ i, (∑ j, q i j) < 1) :
    Function.Injective (curvature w a q).mulVec :=
  (curvature_posDef w a q hw ha hq hout).mulVec_injective

/-- Each firm's principal block is positive definite. The injective map
selects its products from the full menu; its complement need not be empty. -/
theorem firm_block_posDef {F : Type*} (select : F → J) (hselect : Function.Injective select)
    (w a : I → ℝ) (q : I → J → ℝ)
    (hw : ∀ i, 0 < w i) (ha : ∀ i, 0 < a i)
    (hq : ∀ i j, 0 < q i j) (hout : ∀ i, (∑ j, q i j) < 1) :
    ((curvature w a q).submatrix select select).PosDef :=
  (curvature_posDef w a q hw ha hq hout).submatrix hselect

/-- A concrete inverse identity discharges the left-inverse premise in the
cost and demand derivative theorems whenever these positivity conditions hold. -/
theorem curvature_inverse_mul (w a : I → ℝ) (q : I → J → ℝ)
    (hw : ∀ i, 0 < w i) (ha : ∀ i, 0 < a i)
    (hq : ∀ i j, 0 < q i j) (hout : ∀ i, (∑ j, q i j) < 1) :
    (curvature w a q)⁻¹ * curvature w a q = 1 := by
  apply Matrix.nonsing_inv_mul
  exact (Matrix.isUnit_iff_isUnit_det _).mp (curvature_isUnit w a q hw ha hq hout)

/-- Every finite within-firm pricing block is invertible under the same
positive-weight and positive-slope conditions. -/
theorem firm_block_isUnit {F : Type*} [Fintype F] [DecidableEq F]
    (select : F → J) (hselect : Function.Injective select)
    (w a : I → ℝ) (q : I → J → ℝ)
    (hw : ∀ i, 0 < w i) (ha : ∀ i, 0 < a i)
    (hq : ∀ i j, 0 < q i j) (hout : ∀ i, (∑ j, q i j) < 1) :
    IsUnit ((curvature w a q).submatrix select select) :=
  (firm_block_posDef select hselect w a q hw ha hq hout).isUnit

end MathEconLib.Examples.Econometrics.PetrinCurvature
