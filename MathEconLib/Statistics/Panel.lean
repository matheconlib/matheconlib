/-
Copyright (c) 2026 Sven Hardy Benson, Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson, Tetsuya Kaji
-/
module

public import MathEconLib.Statistics.LinearRegression
public import Mathlib.Data.Fintype.Prod
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Ring

/-!
# Within-unit regression with redundant controls

A panel is a finite type `R` of observed rows with a map `unit : R → I` that says which unit each
row belongs to. Units may be observed any number of times, so unbalanced panels are included. In a
balanced panel with units `I` and dates `T`, the rows are `I × T` and the map is `Prod.fst`.

The controls are an intercept and a dummy for every unit. They are redundant, because the dummies
sum to the intercept. Residualizing against them subtracts the unit mean, taken over the rows in
which the unit is observed. By the Frisch–Waugh–Lovell theorem, the target coefficients of the
regression with these controls are exactly the least-squares coefficients of the demeaned
regression. No rank condition is imposed on the target regressors, so a time-invariant regressor,
whose coefficient the unit dummies leave unrestricted, is allowed.

Taking `unit` to be the date of each row gives the same results for date effects. Two-way effects,
with controls for units and dates together, are not covered.

These are finite-sample identities. They involve no probability and no exogeneity assumption.
-/

@[expose] public noncomputable section

namespace MathEconLib.Statistics.Panel

open Submodule LinearRegression Finset
open scoped InnerProductSpace

variable {R I : Type*} (unit : R → I)

/-- The design with an intercept and a dummy for every unit. The first coefficient is the intercept,
and the second gives the adjustment for each unit. -/
def controls : (ℝ × (I → ℝ)) →ₗ[ℝ] EuclideanSpace ℝ R where
  toFun a := WithLp.toLp 2 fun r ↦ a.1 + a.2 (unit r)
  map_add' a b := by ext; simp; ring
  map_smul' c a := by ext; simp [mul_add]

@[simp]
theorem controls_apply (a : ℝ × (I → ℝ)) (r : R) : controls unit a r = a.1 + a.2 (unit r) := rfl

/-- Adding a constant to the intercept and subtracting it from every unit dummy leaves the fitted
controls unchanged. -/
theorem shift_mem_ker (c : ℝ) : (c, fun _ ↦ -c) ∈ (controls unit).ker := by
  rw [LinearMap.mem_ker]
  ext
  simp

/-- The map that takes deviations from unit means. It is the residual maker for the intercept and
the unit dummies, and `unitDemean_apply` evaluates it. -/
abbrev unitDemean [Fintype R] : EuclideanSpace ℝ R →L[ℝ] EuclideanSpace ℝ R :=
  residualMaker (controls unit)

variable [Fintype R] [DecidableEq I]

/-- The average of `y` over the rows in which unit `i` is observed. It is zero for a unit that is
never observed. -/
def unitMean (y : EuclideanSpace ℝ R) (i : I) : ℝ :=
  (∑ r with unit r = i, y r) / #{r | unit r = i}

/-- In a balanced panel, the unit mean is the average over all dates. -/
theorem unitMean_fst {T : Type*} [Fintype I] [Fintype T] (y : EuclideanSpace ℝ (I × T)) (i : I) :
    unitMean Prod.fst y i = (∑ t, y (i, t)) / Fintype.card T := by
  have h : ({r | r.1 = i} : Finset (I × T)) = {i} ×ˢ univ := by
    ext ⟨j, t⟩
    simp [eq_comm]
  rw [unitMean, h, sum_product, sum_singleton, card_product, card_singleton, one_mul, card_univ]

/-- Residualizing against the intercept and the unit dummies subtracts the unit mean. -/
theorem unitDemean_apply (y : EuclideanSpace ℝ R) (r : R) :
    unitDemean unit y r = y r - unitMean unit y (unit r) := by
  have h : unitDemean unit y = y - controls unit (0, unitMean unit y) := by
    refine (residualMaker_apply_eq_iff _ _ _).2 ⟨?_, by simp⟩
    rw [mem_orthogonal']
    rintro _ ⟨a, rfl⟩
    rw [PiLp.inner_apply, ← sum_fiberwise_of_maps_to (t := univ.image unit) (g := unit) (by simp)]
    refine sum_eq_zero fun i hi ↦ ?_
    have hn : (#{r | unit r = i} : ℝ) ≠ 0 := by
      obtain ⟨r, -, hr⟩ := mem_image.1 hi
      exact Nat.cast_ne_zero.2 (card_ne_zero_of_mem (mem_filter.2 ⟨mem_univ r, hr⟩))
    calc
      _ = ∑ r with unit r = i, (a.1 + a.2 i) * (y r - unitMean unit y i) :=
        sum_congr rfl fun r hr ↦ by simp [(mem_filter.1 hr).2]
      _ = 0 := by
        rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, unitMean, mul_div_cancel₀ _ hn,
          sub_self, mul_zero]
  simp [h]

section Within

variable {B : Type*} [AddCommGroup B] [Module ℝ B] {X W : B →ₗ[ℝ] EuclideanSpace ℝ R}
  {y v : EuclideanSpace ℝ R} (hW : ∀ b r, W b r = X b r - unitMean unit (X b) (unit r))
  (hv : ∀ r, v r = y r - unitMean unit y (unit r))

include hW in
private theorem unitDemean_comp_eq : (unitDemean unit).toLinearMap.comp X = W := by
  ext b r
  exact (unitDemean_apply unit (X b) r).trans (hW b r).symm

include hv in
private theorem unitDemean_eq : unitDemean unit y = v := by
  ext r
  exact (unitDemean_apply unit y r).trans (hv r).symm

include hW hv

/-- The within theorem. Let `W` and `v` be the target design and the outcome in deviations from unit
means, either constructed separately or given by `unitDemean`. A target coefficient vector extends
to a least-squares solution with an intercept and all unit dummies exactly when it solves the
demeaned regression. -/
theorem within_iff (b : B) :
    (∃ a, IsLeastSquaresCoeff ((controls unit).coprod X) y (a, b)) ↔ IsLeastSquaresCoeff W v b := by
  rw [frisch_waugh_lovell, unitDemean_comp_eq unit hW, unitDemean_eq unit hv]

/-- The within theorem as an equality of coefficient sets. -/
theorem image_snd_leastSquaresCoeffs_controls :
    Prod.snd '' leastSquaresCoeffs ((controls unit).coprod X) y = leastSquaresCoeffs W v := by
  rw [image_snd_leastSquaresCoeffs, unitDemean_comp_eq unit hW, unitDemean_eq unit hv]

/-- The regression with an intercept and all unit dummies has the same residual as the demeaned
regression. -/
theorem residual_eq_within {a : ℝ × (I → ℝ)} {b : B}
    (h : IsLeastSquaresCoeff ((controls unit).coprod X) y (a, b)) :
    y - (controls unit).coprod X (a, b) = v - W b := by
  rw [residual_eq_of_isLeastSquaresCoeff _ _ h, unitDemean_comp_eq unit hW,
    unitDemean_eq unit hv]

end Within

end MathEconLib.Statistics.Panel
