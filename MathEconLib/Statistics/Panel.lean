/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Statistics.LinearRegression
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Ring

/-!
# Within-unit regression with redundant controls

A balanced panel can retain the intercept and all unit indicators. Subtracting the
unit mean is the residual maker, so the coefficient-set FWL theorem applies directly.
-/

@[expose] public noncomputable section

namespace MathEconLib.Statistics.Panel

open Submodule LinearRegression Finset
open scoped InnerProductSpace

variable {I T : Type*} [Fintype I] [Fintype T]

/-- Intercept and one unrestricted intercept adjustment per unit. -/
def controls (I T : Type*) [Fintype I] [Fintype T] :
    (ℝ × (I → ℝ)) →ₗ[ℝ] EuclideanSpace ℝ (I × T) where
  toFun a := WithLp.toLp 2 fun it ↦ a.1 + a.2 it.1
  map_add' a b := by ext; simp; ring
  map_smul' r a := by ext; simp [mul_add]

theorem shift_mem_ker (r : ℝ) :
    (r, fun _ ↦ -r) ∈ LinearMap.ker (controls I T) := by
  rw [LinearMap.mem_ker]
  ext
  simp [controls]

variable [Nonempty T]

/-- Sample average over dates for a given unit. -/
def unitMean (y : EuclideanSpace ℝ (I × T)) (i : I) : ℝ :=
  (∑ t, y (i, t)) / Fintype.card T

theorem residualMaker_apply (y : EuclideanSpace ℝ (I × T)) (i : I) (t : T) :
    residualMaker (controls I T) y (i, t) = y (i, t) - unitMean y i := by
  let z := controls I T (0, unitMean y)
  have ho : y - z ∈ (controls I T).rangeᗮ := by
    rw [mem_orthogonal']
    rintro _ ⟨a, rfl⟩
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    refine sum_eq_zero fun j _ ↦ ?_
    simp only [PiLp.sub_apply,
      z, controls, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, zero_add]
    have hn : (Fintype.card T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [← mul_sum, sum_sub_distrib, unitMean, mul_div_cancel₀ _ hn]
  have hp : (controls I T).range.starProjection y = z :=
    eq_starProjection_of_mem_orthogonal ((controls I T).mem_range_self _) ho
  rw [residualMaker, starProjection_orthogonal_val, hp]
  simp [z, controls]

theorem within_iff {B : Type*} [AddCommGroup B] [Module ℝ B]
    (X W : B →ₗ[ℝ] EuclideanSpace ℝ (I × T)) (y v : EuclideanSpace ℝ (I × T))
    (hW : ∀ b i t, W b (i, t) = X b (i, t) - unitMean (X b) i)
    (hv : ∀ i t, v (i, t) = y (i, t) - unitMean y i) (b : B) :
    (∃ a, IsLeastSquaresCoeff ((controls I T).coprod X) y (a, b)) ↔
      IsLeastSquaresCoeff W v b := by
  have hw : (residualMaker (controls I T)).toLinearMap.comp X = W := by
    ext b ⟨i, t⟩
    exact (residualMaker_apply (X b) i t).trans (hW b i t).symm
  have hy : residualMaker (controls I T) y = v := by
    ext ⟨i, t⟩
    exact (residualMaker_apply y i t).trans (hv i t).symm
  rw [frisch_waugh_lovell, hw, hy]

end MathEconLib.Statistics.Panel
