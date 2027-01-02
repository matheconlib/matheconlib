/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Probability.FinDist.ConditionalProjection
public import MathEconLib.Statistics.LinearRegression
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Conditional means as weighted least squares

Regress an outcome on one indicator for each value of a report. Scaling each row by
the square root of its probability makes the Euclidean loss the expected squared error.
The normal equations are exactly the conditional-mean restrictions on positive-mass groups.

Only the row type needs to be finite. The group coefficients are an arbitrary function
of the report. Unused groups and groups containing only null rows impose no restrictions.
The fitted vector is unique, and residualization subtracts the group mean before scaling.

This connects finite conditional prediction (#2157) to the weighted within transformation
in #1867. The group design has the same fitted values as an intercept and all group
indicators, since the intercept can be absorbed into each group coefficient.
-/

@[expose] public noncomputable section

namespace MathEconLib.Statistics.LinearRegression

open MathEconLib.Probability Submodule
open scoped InnerProductSpace

variable {Ω G : Type*} [Fintype Ω] (d : FinDist Ω) (g : Ω → G)

/-- Multiply each row by the square root of its probability. Null rows map to zero. -/
def weightedRows : (Ω → ℝ) →ₗ[ℝ] EuclideanSpace ℝ Ω where
  toFun y := WithLp.toLp 2 fun i ↦ Real.sqrt (d.pmf i) * y i
  map_add' y z := by ext; simp [mul_add]
  map_smul' c y := by ext; simp [mul_left_comm]

@[simp]
theorem weightedRows_apply (y : Ω → ℝ) (i : Ω) :
    weightedRows d y i = Real.sqrt (d.pmf i) * y i := rfl

/-- The weighted group indicators send coefficients to the corresponding scaled fits. -/
def weightedGroupDesign : (G → ℝ) →ₗ[ℝ] EuclideanSpace ℝ Ω :=
  (weightedRows d).comp (LinearMap.funLeft ℝ ℝ g)

@[simp]
theorem weightedGroupDesign_apply (m : G → ℝ) (i : Ω) :
    weightedGroupDesign d g m i = Real.sqrt (d.pmf i) * m (g i) := rfl

/-- Scaling both arguments converts an ordinary inner product to a weighted moment. -/
theorem inner_weightedRows (y z : Ω → ℝ) :
    ⟪weightedRows d y, weightedRows d z⟫_ℝ = d.expect (fun i ↦ y i * z i) := by
  rw [PiLp.inner_apply, FinDist.expect_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (Real.sqrt (d.pmf i) * z i) * (Real.sqrt (d.pmf i) * y i) = d.pmf i * (y i * z i)
  rw [mul_mul_mul_comm, Real.mul_self_sqrt (d.nonneg i), mul_comm (z i)]

/-- The squared Euclidean residual is the expected squared prediction error. -/
theorem norm_sub_weightedGroupDesign_sq (y : Ω → ℝ) (m : G → ℝ) :
    ‖weightedRows d y - weightedGroupDesign d g m‖ ^ 2 =
      d.expect (fun i ↦ (y i - m (g i)) ^ 2) := by
  change ‖weightedRows d y - weightedRows d (m ∘ g)‖ ^ 2 = _
  rw [← map_sub, ← real_inner_self_eq_norm_sq, inner_weightedRows]
  simp only [Pi.sub_apply, Function.comp_apply, sq]

/-- Two coefficient functions give the same fit exactly when their predictions agree
on the support. Coefficients on all other groups are free. -/
theorem weightedGroupDesign_eq_iff (m n : G → ℝ) :
    weightedGroupDesign d g m = weightedGroupDesign d g n ↔
      ∀ i, 0 < d.pmf i → m (g i) = n (g i) := by
  change weightedRows d (m ∘ g) = weightedGroupDesign d g n ↔ _
  rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, norm_sub_weightedGroupDesign_sq]
  exact d.expect_sq_sub_eq_zero_iff (m ∘ g) (n ∘ g)

variable [DecidableEq G]

/-- The normal equations for group indicators characterize all versions of the
conditional mean, including when the report type is infinite. -/
theorem isLeastSquaresCoeff_weightedGroupDesign_iff (y : Ω → ℝ) (m : G → ℝ) :
    IsLeastSquaresCoeff (weightedGroupDesign d g) (weightedRows d y) m ↔
      d.IsFiberMean g y m := by
  rw [IsLeastSquaresCoeff, mem_orthogonal', FinDist.isFiberMean_iff]
  have h (b : G → ℝ) :
      ⟪weightedRows d y - weightedGroupDesign d g m, weightedGroupDesign d g b⟫_ℝ =
        d.expect (fun i ↦ b (g i) * (y i - m (g i))) := by
    change ⟪weightedRows d y - weightedRows d (m ∘ g), weightedRows d (b ∘ g)⟫_ℝ = _
    rw [← map_sub, real_inner_comm, inner_weightedRows]
    rfl
  constructor
  · intro ho b
    exact (h b).symm.trans (ho _ (LinearMap.mem_range_self _ b))
  · rintro hm _ ⟨b, rfl⟩
    exact (h b).trans (hm b)

/-- Residualizing against the weighted group indicators is weighted demeaning. -/
theorem residualMaker_weightedGroupDesign {y : Ω → ℝ} {m : G → ℝ}
    (hm : d.IsFiberMean g y m) :
    residualMaker (weightedGroupDesign d g) (weightedRows d y) =
      weightedRows d (fun i ↦ y i - m (g i)) := by
  have h := (isLeastSquaresCoeff_weightedGroupDesign_iff d g y m).mpr hm
  rw [isLeastSquaresCoeff_iff_fitted_eq_starProjection] at h
  rw [residualMaker, starProjection_orthogonal_val, ← h]
  exact (map_sub (weightedRows d) y (m ∘ g)).symm

end MathEconLib.Statistics.LinearRegression
