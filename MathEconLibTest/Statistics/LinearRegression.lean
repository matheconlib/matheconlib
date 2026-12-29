/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib.Statistics.LinearRegression

/-!
# Public linear regression interface

These checks pin the signatures of least squares and Frisch–Waugh–Lovell and exercise the
coefficient-set theorem in a regression with two identical control columns.
-/

set_option linter.privateModule false

open scoped InnerProductSpace
open Submodule MathEconLib.Statistics.LinearRegression

section Signatures

variable {A B E : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

example : (B →ₗ[ℝ] E) → E → B → Prop := IsLeastSquaresCoeff

example : (B →ₗ[ℝ] E) → E → Set B := leastSquaresCoeffs

example (X : B →ₗ[ℝ] E) (y : E) (b : B) :
    IsLeastSquaresCoeff X y b ↔ ∀ b', ‖y - X b‖ ≤ ‖y - X b'‖ :=
  isLeastSquaresCoeff_iff_norm_le X y b

example (X : B →ₗ[ℝ] E) [X.range.HasOrthogonalProjection] (y : E) (b : B) :
    IsLeastSquaresCoeff X y b ↔ X b = X.range.starProjection y :=
  isLeastSquaresCoeff_iff_fitted_eq_starProjection X y b

example (X : B →ₗ[ℝ] E) [X.range.HasOrthogonalProjection] (y : E) :
    ∃ b, IsLeastSquaresCoeff X y b :=
  exists_isLeastSquaresCoeff X y

example {X : B →ₗ[ℝ] E} {y : E} {b b' : B}
    (h : IsLeastSquaresCoeff X y b) (h' : IsLeastSquaresCoeff X y b') : X b = X b' :=
  fitted_eq_of_isLeastSquaresCoeff h h'

noncomputable example (C : A →ₗ[ℝ] E) [C.rangeᗮ.HasOrthogonalProjection] : E →L[ℝ] E :=
  residualMaker C

example (C : A →ₗ[ℝ] E) (X : B →ₗ[ℝ] E) [C.rangeᗮ.HasOrthogonalProjection]
    {y : E} {a : A} {b : B} (h : IsLeastSquaresCoeff (C.coprod X) y (a, b)) :
    y - (C.coprod X) (a, b) = residualMaker C y - ((residualMaker C).toLinearMap.comp X) b :=
  residual_eq_of_isLeastSquaresCoeff C X h

example (C : A →ₗ[ℝ] E) (X : B →ₗ[ℝ] E) [C.rangeᗮ.HasOrthogonalProjection]
    (y : E) (b : B) :
    IsLeastSquaresCoeff ((residualMaker C).toLinearMap.comp X) y b ↔
      IsLeastSquaresCoeff ((residualMaker C).toLinearMap.comp X) (residualMaker C y) b :=
  isLeastSquaresCoeff_residualized_iff C X y b

example (C : A →ₗ[ℝ] E) [C.range.HasOrthogonalProjection] (y u : E) :
    residualMaker C y = u ↔ u ∈ C.rangeᗮ ∧ y - u ∈ C.range :=
  residualMaker_apply_eq_iff C y u

example (C : A →ₗ[ℝ] E) (X : B →ₗ[ℝ] E) [C.range.HasOrthogonalProjection] (y : E) (b : B) :
    (∃ a, IsLeastSquaresCoeff (C.coprod X) y (a, b)) ↔
      IsLeastSquaresCoeff ((residualMaker C).toLinearMap.comp X) (residualMaker C y) b :=
  frisch_waugh_lovell C X y b

example (C : A →ₗ[ℝ] E) (X : B →ₗ[ℝ] E) [C.range.HasOrthogonalProjection] (y : E) :
    Prod.snd '' leastSquaresCoeffs (C.coprod X) y =
      leastSquaresCoeffs ((residualMaker C).toLinearMap.comp X) (residualMaker C y) :=
  image_snd_leastSquaresCoeffs C X y

end Signatures

namespace DuplicateControls

local notation "Observations" => EuclideanSpace ℝ (Fin 3)

private noncomputable def coordinateColumn (i : Fin 3) : ℝ →ₗ[ℝ] Observations :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap.comp
    (LinearMap.single ℝ (fun _ : Fin 3 ↦ ℝ) i)

private noncomputable def controls : (ℝ × ℝ) →ₗ[ℝ] Observations :=
  (coordinateColumn 0).comp (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ)

private noncomputable def target : ℝ →ₗ[ℝ] Observations := coordinateColumn 1

private noncomputable def outcome : Observations :=
  EuclideanSpace.single 0 4 + EuclideanSpace.single 1 5 + EuclideanSpace.single 2 1

private noncomputable def residual : Observations := EuclideanSpace.single 2 1

private theorem controls_apply (a : ℝ × ℝ) :
    controls a = EuclideanSpace.single 0 (a.1 + a.2) := rfl

private theorem target_apply (b : ℝ) : target b = EuclideanSpace.single 1 b := rfl

private theorem residualMaker_eq_self {v : Observations} (hv : v 0 = 0) :
    residualMaker controls v = v := by
  apply starProjection_eq_self_iff.mpr
  rw [mem_orthogonal]
  rintro _ ⟨a, rfl⟩
  rw [controls_apply, EuclideanSpace.inner_single_left, hv, mul_zero]

private theorem residualized_target :
    (residualMaker controls).toLinearMap.comp target = target := by
  apply LinearMap.ext
  intro b
  exact residualMaker_eq_self (by simp [target_apply])

private theorem residualized_outcome : residualMaker controls outcome = target 5 + residual := by
  have hzero : residualMaker controls (controls (4, 0)) = 0 :=
    starProjection_orthogonal_apply_eq_zero (LinearMap.mem_range_self controls (4, 0))
  have ht : residualMaker controls (target 5) = target 5 :=
    LinearMap.congr_fun residualized_target 5
  have hr : residualMaker controls residual = residual :=
    residualMaker_eq_self (by simp [residual])
  have hy : outcome = controls (4, 0) + target 5 + residual := by
    simp [outcome, controls_apply, target_apply, residual]
  rw [hy, map_add, map_add, hzero, ht, hr, zero_add]

private theorem target_set :
    Prod.snd '' leastSquaresCoeffs (controls.coprod target) outcome = {5} := by
  rw [image_snd_leastSquaresCoeffs, residualized_target, residualized_outcome]
  ext b
  change IsLeastSquaresCoeff target (target 5 + residual) b ↔ b ∈ ({5} : Set ℝ)
  rw [IsLeastSquaresCoeff, mem_orthogonal', Set.mem_singleton_iff]
  constructor
  · intro h
    have h₁ := h (target 1) (target.mem_range_self 1)
    rw [target_apply 1, EuclideanSpace.inner_single_right] at h₁
    have hb : (5 : ℝ) - b = 0 := by simpa [target_apply, residual] using h₁
    exact (sub_eq_zero.mp hb).symm
  · rintro rfl _ ⟨b', rfl⟩
    rw [add_sub_cancel_left, target_apply, EuclideanSpace.inner_single_right]
    simp [residual]

private theorem joint_solution (a : ℝ × ℝ) (ha : a.1 + a.2 = 4) :
    IsLeastSquaresCoeff (controls.coprod target) outcome (a, 5) := by
  rw [IsLeastSquaresCoeff, mem_orthogonal']
  rintro _ ⟨c, rfl⟩
  have hres : outcome - (controls.coprod target) (a, 5) = residual := by
    simp [LinearMap.coprod_apply, controls_apply, target_apply, outcome, ha, residual]
  rw [hres, LinearMap.coprod_apply, inner_add_right, controls_apply, target_apply]
  simp [EuclideanSpace.inner_single_right, residual]

example : (4, 0) ≠ ((0, 4) : ℝ × ℝ) ∧
    IsLeastSquaresCoeff (controls.coprod target) outcome ((4, 0), 5) ∧
    IsLeastSquaresCoeff (controls.coprod target) outcome ((0, 4), 5) :=
  ⟨by simp, joint_solution (4, 0) (by simp), joint_solution (0, 4) (by simp)⟩

example {a : ℝ × ℝ} {b : ℝ} (h : IsLeastSquaresCoeff (controls.coprod target) outcome (a, b)) :
    outcome - (controls.coprod target) (a, b) = residual := by
  have hb : b ∈ Prod.snd '' leastSquaresCoeffs (controls.coprod target) outcome := ⟨(a, b), h, rfl⟩
  rw [target_set, Set.mem_singleton_iff] at hb
  rw [residual_eq_of_isLeastSquaresCoeff controls target h, residualized_target,
    residualized_outcome, hb, add_sub_cancel_left]

end DuplicateControls
