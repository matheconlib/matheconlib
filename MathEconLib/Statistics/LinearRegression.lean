/-
Copyright (c) 2026 Sven Hardy Benson, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson, Bo Cowgill
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Prod

import Mathlib.Tactic.Abel

/-!
# Least squares and the Frisch–Waugh–Lovell theorem

A real linear design map `X` sends a coefficient vector to its fitted vector in an inner-product
space. Least-squares coefficients make the residual orthogonal to `X.range`, equivalently
minimizing its norm. When `X.range` admits an orthogonal projection, least-squares coefficients
exist and their fitted vector is the projection of the outcome onto `X.range`.

With control and target designs `C` and `X`, the joint design `C.coprod X` sends `(a, b)` to
`C a + X b`. If `C.range` admits an orthogonal projection, the Frisch–Waugh–Lovell theorem
identifies the entire set of jointly optimal target coefficients with the least-squares coefficient
set after projecting the outcome and target design off `C.range`. Coefficients may be nonunique.

## References

Ragnar Frisch and Frederick V. Waugh (1933), *Partial Time Regressions as Compared with
Individual Trends*, *Econometrica* **1**(4), 387–401.
[DOI: 10.2307/1907330](https://doi.org/10.2307/1907330).

Michael C. Lovell (1963), *Seasonal Adjustment of Economic Time Series and Multiple Regression
Analysis*, *Journal of the American Statistical Association* **58**(304), 993–1010, Theorem 4.1.
[DOI: 10.1080/01621459.1963.10480682](https://doi.org/10.1080/01621459.1963.10480682).
-/

@[expose] public section

open Submodule
open scoped InnerProductSpace

namespace MathEconLib.Statistics.LinearRegression

variable {A B E : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A coefficient vector solves the least-squares normal equations when its residual is orthogonal
to the range of the design. -/
def IsLeastSquaresCoeff (X : B →ₗ[ℝ] E) (y : E) (b : B) : Prop :=
  y - X b ∈ X.rangeᗮ

/-- The set of all least-squares coefficient vectors for the design `X` and outcome `y`. -/
def leastSquaresCoeffs (X : B →ₗ[ℝ] E) (y : E) : Set B :=
  {b | IsLeastSquaresCoeff X y b}

private theorem isLeastSquaresCoeff_iff_inner (X : B →ₗ[ℝ] E) (y : E) (b : B) :
    IsLeastSquaresCoeff X y b ↔ ∀ b', ⟪y - X b, X b'⟫_ℝ = 0 := by
  rw [IsLeastSquaresCoeff, mem_orthogonal']
  constructor
  · intro h b'
    exact h _ (X.mem_range_self b')
  · rintro h _ ⟨b', rfl⟩
    exact h b'

/-- The normal equations hold exactly when the coefficient vector minimizes the residual norm. -/
theorem isLeastSquaresCoeff_iff_norm_le (X : B →ₗ[ℝ] E) (y : E) (b : B) :
    IsLeastSquaresCoeff X y b ↔ ∀ b', ‖y - X b‖ ≤ ‖y - X b'‖ := by
  have hbounded : BddBelow (Set.range fun w : X.range ↦ ‖y - (w : E)‖) :=
    ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
  rw [IsLeastSquaresCoeff, mem_orthogonal',
    ← norm_eq_iInf_iff_real_inner_eq_zero X.range (X.mem_range_self b)]
  constructor
  · intro h b'
    rw [h]
    exact ciInf_le hbounded (⟨_, X.mem_range_self b'⟩ : X.range)
  · intro h
    refine le_antisymm (le_ciInf fun w ↦ ?_)
      (ciInf_le hbounded (⟨_, X.mem_range_self b⟩ : X.range))
    obtain ⟨w, ⟨b', rfl⟩⟩ := w
    exact h b'

/-- A coefficient vector solves least squares exactly when its fitted vector is the orthogonal
projection of the outcome onto the design range. -/
theorem isLeastSquaresCoeff_iff_fitted_eq_starProjection (X : B →ₗ[ℝ] E)
    [X.range.HasOrthogonalProjection] (y : E) (b : B) :
    IsLeastSquaresCoeff X y b ↔ X b = X.range.starProjection y := by
  refine ⟨fun h ↦ (eq_starProjection_of_mem_orthogonal (X.mem_range_self b) h).symm, ?_⟩
  intro h
  change y - X b ∈ X.rangeᗮ
  rw [h]
  exact sub_starProjection_mem_orthogonal y

/-- Every outcome admits a least-squares coefficient vector when the design range has an
orthogonal projection. -/
theorem exists_isLeastSquaresCoeff (X : B →ₗ[ℝ] E) [X.range.HasOrthogonalProjection] (y : E) :
    ∃ b, IsLeastSquaresCoeff X y b := by
  obtain ⟨b, hb⟩ := starProjection_apply_mem X.range y
  exact ⟨b, (isLeastSquaresCoeff_iff_fitted_eq_starProjection X y b).2 hb⟩

/-- Any two least-squares coefficient vectors for the same outcome give the same fitted vector. -/
theorem fitted_eq_of_isLeastSquaresCoeff {X : B →ₗ[ℝ] E} {y : E} {b b' : B}
    (h : IsLeastSquaresCoeff X y b) (h' : IsLeastSquaresCoeff X y b') : X b = X b' := by
  have horth : X b - X b' ∈ X.rangeᗮ := by
    simpa only [sub_sub_sub_cancel_left] using X.rangeᗮ.sub_mem h' h
  have hrange : X b - X b' ∈ X.range := X.range.sub_mem (X.mem_range_self b) (X.mem_range_self b')
  have hboth : X b - X b' ∈ X.range ⊓ X.rangeᗮ := ⟨hrange, horth⟩
  rw [inf_orthogonal_eq_bot, mem_bot] at hboth
  exact sub_eq_zero.mp hboth

/-- Orthogonal projection onto the complement of the control design's range. -/
noncomputable def residualMaker (C : A →ₗ[ℝ] E) [C.rangeᗮ.HasOrthogonalProjection] :
    E →L[ℝ] E := C.rangeᗮ.starProjection

section Residualization

variable (C : A →ₗ[ℝ] E) (X : B →ₗ[ℝ] E) [C.rangeᗮ.HasOrthogonalProjection]

private theorem residualMaker_apply_control (a : A) : residualMaker C (C a) = 0 := by
  have hw : C a ∈ C.rangeᗮᗮ := C.range.le_orthogonal_orthogonal (C.mem_range_self a)
  rw [← ker_starProjection] at hw
  exact hw

private theorem residualMaker_sub (y : E) (b : B) :
    residualMaker C y - ((residualMaker C).toLinearMap.comp X) b =
      residualMaker C (y - X b) := by simp

/-- The residual of a joint least-squares fit equals the residual obtained by using its target
coefficients with the residualized outcome and design. -/
theorem residual_eq_of_isLeastSquaresCoeff {y : E} {a : A} {b : B}
    (h : IsLeastSquaresCoeff (C.coprod X) y (a, b)) :
    y - (C.coprod X) (a, b) = residualMaker C y - ((residualMaker C).toLinearMap.comp X) b := by
  have hcontrol : C.range ≤ (C.coprod X).range := by
    rw [LinearMap.range_coprod]
    exact le_sup_left
  have hfix : residualMaker C (y - (C.coprod X) (a, b)) = y - (C.coprod X) (a, b) :=
    starProjection_eq_self_iff.mpr (orthogonal_le hcontrol h)
  calc
    y - (C.coprod X) (a, b) = residualMaker C (y - (C.coprod X) (a, b)) := hfix.symm
    _ = residualMaker C y - ((residualMaker C).toLinearMap.comp X) b := by
      rw [residualMaker_sub, LinearMap.coprod_apply,
        show y - (C a + X b) = (y - X b) - C a by abel,
        map_sub, residualMaker_apply_control, sub_zero]

/-- With the target design residualized against the controls, the least-squares coefficients are
unchanged when the outcome is also residualized. -/
theorem isLeastSquaresCoeff_residualized_iff (y : E) (b : B) :
    IsLeastSquaresCoeff ((residualMaker C).toLinearMap.comp X) y b ↔
      IsLeastSquaresCoeff ((residualMaker C).toLinearMap.comp X) (residualMaker C y) b := by
  simp only [isLeastSquaresCoeff_iff_inner, LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  have hd : y - residualMaker C y ∈ C.rangeᗮᗮ := sub_starProjection_mem_orthogonal y
  apply forall_congr'
  intro b'
  have hm : residualMaker C (X b') ∈ C.rangeᗮ := starProjection_apply_mem _ _
  rw [show y - residualMaker C (X b) = (y - residualMaker C y) +
        (residualMaker C y - residualMaker C (X b)) by abel, inner_add_left,
    inner_left_of_mem_orthogonal hm hd, zero_add]

end Residualization

section FrischWaughLovell

variable (C : A →ₗ[ℝ] E) (X : B →ₗ[ℝ] E) [C.range.HasOrthogonalProjection]

omit [AddCommGroup B] [Module ℝ B] in
/-- The residual is the only vector orthogonal to the controls that differs from the outcome by a
fitted control vector. -/
theorem residualMaker_apply_eq_iff (y u : E) :
    residualMaker C y = u ↔ u ∈ C.rangeᗮ ∧ y - u ∈ C.range := by
  rw [residualMaker, starProjection_orthogonal_val]
  constructor
  · rintro rfl
    exact ⟨sub_starProjection_mem_orthogonal y, by
      rw [sub_sub_cancel]; exact starProjection_apply_mem _ _⟩
  · rintro ⟨hu, hy⟩
    rw [eq_starProjection_of_mem_orthogonal hy (by rwa [sub_sub_cancel]), sub_sub_cancel]

private theorem residualized_norm_eq_infDist (v : E) :
    ‖residualMaker C v‖ = Metric.infDist v C.range := by
  simpa only [residualMaker, starProjection_orthogonal_val, dist_eq_norm] using
    (dist_starProjection_eq_infDist C.range v)

private theorem residualized_norm_le_joint (y : E) (a : A) (b : B) :
    ‖residualMaker C (y - X b)‖ ≤ ‖y - (C.coprod X) (a, b)‖ := by
  have h := Metric.infDist_le_dist_of_mem (x := y - X b) (C.mem_range_self a)
  rw [residualized_norm_eq_infDist, LinearMap.coprod_apply]
  rw [dist_eq_norm, show y - X b - C a = y - (C a + X b) by abel] at h
  exact h

private theorem exists_control_residual_eq (y : E) (b : B) :
    ∃ a, y - (C.coprod X) (a, b) = residualMaker C (y - X b) := by
  obtain ⟨a, ha⟩ := starProjection_apply_mem C.range (y - X b)
  refine ⟨a, ?_⟩
  rw [LinearMap.coprod_apply, show y - (C a + X b) = y - X b - C a by abel, ha]
  exact (starProjection_orthogonal_val (K := C.range) (y - X b)).symm

/-- In the Frisch–Waugh–Lovell theorem, a target coefficient vector extends to a joint least-squares
solution exactly when it solves least squares for the residualized outcome and target design. -/
theorem frisch_waugh_lovell (y : E) (b : B) :
    (∃ a, IsLeastSquaresCoeff (C.coprod X) y (a, b)) ↔
      IsLeastSquaresCoeff ((residualMaker C).toLinearMap.comp X) (residualMaker C y) b := by
  simp_rw [isLeastSquaresCoeff_iff_norm_le, residualMaker_sub]
  constructor
  · rintro ⟨a, ha⟩ b'
    obtain ⟨a', ha'⟩ := exists_control_residual_eq C X y b'
    exact (residualized_norm_le_joint C X y a b).trans ((ha (a', b')).trans_eq (congrArg norm ha'))
  · intro hb
    obtain ⟨a, ha⟩ := exists_control_residual_eq C X y b
    refine ⟨a, fun ⟨a', b'⟩ ↦ ?_⟩
    rw [ha]
    exact (hb b').trans (residualized_norm_le_joint C X y a' b')

/-- Projecting the joint least-squares coefficient set onto the target coordinates gives the
least-squares coefficient set of the residualized regression. -/
theorem image_snd_leastSquaresCoeffs (y : E) :
    Prod.snd '' leastSquaresCoeffs (C.coprod X) y =
      leastSquaresCoeffs ((residualMaker C).toLinearMap.comp X) (residualMaker C y) := by
  ext b
  constructor
  · rintro ⟨⟨a, b'⟩, h, rfl⟩
    exact (frisch_waugh_lovell C X y b').mp ⟨a, h⟩
  · intro h
    obtain ⟨a, ha⟩ := (frisch_waugh_lovell C X y b).mpr h
    exact ⟨(a, b), ha, rfl⟩

end FrischWaughLovell

end MathEconLib.Statistics.LinearRegression
