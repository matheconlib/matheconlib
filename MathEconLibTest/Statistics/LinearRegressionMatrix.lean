/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib.Statistics.LinearRegression.Matrix

/-!
# Public matrix regression interface

These checks pin the real matrix formulas and apply the target coefficient
formula with two identical controls and one independent target column.
-/

set_option linter.privateModule false

open Matrix MathEconLib.Statistics.LinearRegression
open scoped InnerProductSpace Matrix

section Signatures

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]

example (X : Matrix ι κ ℝ) (y : EuclideanSpace ℝ ι) (b : EuclideanSpace ℝ κ) :
    IsLeastSquaresCoeff X.toEuclideanLin y b ↔ Xᵀ *ᵥ (y.ofLp - X *ᵥ b.ofLp) = 0 :=
  isLeastSquaresCoeff_toEuclideanLin_iff X y b

example (X : Matrix ι κ ℝ) (hX : Function.Injective X.toEuclideanLin) (y : EuclideanSpace ℝ ι) :
    leastSquaresCoeffs X.toEuclideanLin y =
      {WithLp.toLp 2 ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y.ofLp))} :=
  leastSquaresCoeffs_toEuclideanLin_eq_singleton X hX y

noncomputable example : Matrix ι μ ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ := residualizedMatrix

example (C : Matrix ι μ ℝ) (X : Matrix ι κ ℝ) :
    (residualizedMatrix C X).toEuclideanLin =
      (residualMaker C.toEuclideanLin).toLinearMap.comp X.toEuclideanLin :=
  toEuclideanLin_residualizedMatrix C X

example (C : Matrix ι μ ℝ) (X : Matrix ι κ ℝ)
    (hX : Function.Injective (residualizedMatrix C X).toEuclideanLin) (y : EuclideanSpace ℝ ι) :
    Prod.snd '' leastSquaresCoeffs (C.toEuclideanLin.coprod X.toEuclideanLin) y =
      {WithLp.toLp 2 (((residualizedMatrix C X)ᵀ * residualizedMatrix C X)⁻¹ *ᵥ
        ((residualizedMatrix C X)ᵀ *ᵥ (residualMaker C.toEuclideanLin y).ofLp))} :=
  image_snd_leastSquaresCoeffs_toEuclideanLin_eq_singleton C X hX y

example (C : Matrix ι μ ℝ) (hC : Function.Injective C.toEuclideanLin) (y : EuclideanSpace ℝ ι) :
    residualMaker C.toEuclideanLin y =
      WithLp.toLp 2 ((1 - C * (Cᵀ * C)⁻¹ * Cᵀ) *ᵥ y.ofLp) :=
  residualMaker_toEuclideanLin_apply_of_injective C hC y

end Signatures

namespace DuplicateMatrixControls

private def controls : Matrix (Fin 3) (Fin 2) ℝ := !![1, 1; 0, 0; 0, 0]

private def target : Matrix (Fin 3) (Fin 1) ℝ := !![0; 1; 0]

private noncomputable def outcome : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![4, 5, 1]

private theorem controls_apply (a : EuclideanSpace ℝ (Fin 2)) :
    controls.toEuclideanLin a = EuclideanSpace.single 0 (a 0 + a 1) := by
  apply WithLp.ofLp_injective
  funext i
  change (controls *ᵥ a.ofLp) i = (EuclideanSpace.single 0 _) i
  fin_cases i <;> simp [controls, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem target_apply (b : EuclideanSpace ℝ (Fin 1)) :
    target.toEuclideanLin b = EuclideanSpace.single 1 (b 0) := by
  apply WithLp.ofLp_injective
  funext i
  change (target *ᵥ b.ofLp) i = (EuclideanSpace.single 1 _) i
  fin_cases i <;> simp [target, Matrix.mulVec, dotProduct]

private theorem residualMaker_eq_self {v : EuclideanSpace ℝ (Fin 3)} (hv : v 0 = 0) :
    residualMaker controls.toEuclideanLin v = v := by
  apply Submodule.starProjection_eq_self_iff.mpr
  rw [Submodule.mem_orthogonal]
  rintro _ ⟨a, rfl⟩
  rw [controls_apply, EuclideanSpace.inner_single_left, hv, mul_zero]

private theorem residualized_target : residualizedMatrix controls target = target := by
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_residualizedMatrix]
  apply LinearMap.ext
  intro b
  exact residualMaker_eq_self (by simp [target_apply])

private theorem residualized_outcome :
    residualMaker controls.toEuclideanLin outcome = WithLp.toLp 2 ![0, 5, 1] := by
  let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 0]
  have hz : residualMaker controls.toEuclideanLin (controls.toEuclideanLin a) = 0 :=
    Submodule.starProjection_orthogonal_apply_eq_zero (controls.toEuclideanLin.mem_range_self a)
  have hy : outcome = controls.toEuclideanLin a +
      WithLp.toLp 2 (![0, 5, 1] : Fin 3 → ℝ) := by
    rw [controls_apply]
    apply WithLp.ofLp_injective
    funext i
    fin_cases i <;> norm_num [outcome, a]
  rw [hy, map_add, hz, zero_add, residualMaker_eq_self (by rfl)]

private theorem target_injective : Function.Injective target.toEuclideanLin := by
  intro b b' h
  apply WithLp.ofLp_injective
  funext i
  fin_cases i
  simpa [target_apply] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h

private theorem target_gram : targetᵀ * target = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  norm_num [target, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]

/-- The two distinct control vectors give the same fitted controls. -/
example : ¬ Function.Injective controls.toEuclideanLin := by
  intro h
  have hfit : controls.toEuclideanLin (WithLp.toLp 2 ![1, 0]) =
      controls.toEuclideanLin (WithLp.toLp 2 ![0, 1]) := by
    rw [controls_apply, controls_apply]
    congr 1
    norm_num
  have he := h hfit
  have h₀ := congrArg (fun a : EuclideanSpace ℝ (Fin 2) ↦ a 0) he
  norm_num at h₀

/-- The matrix formula still gives target coefficient five when the controls have duplicate
columns. -/
example : Prod.snd '' leastSquaresCoeffs (controls.toEuclideanLin.coprod target.toEuclideanLin)
    outcome = {WithLp.toLp 2 (![5] : Fin 1 → ℝ)} := by
  have hinj : Function.Injective (residualizedMatrix controls target).toEuclideanLin :=
    residualized_target.symm ▸ target_injective
  rw [image_snd_leastSquaresCoeffs_toEuclideanLin_eq_singleton _ _ hinj, residualized_target,
    target_gram, inv_one, Matrix.one_mulVec, residualized_outcome]
  congr 2
  funext i
  fin_cases i
  norm_num [target, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

end DuplicateMatrixControls
