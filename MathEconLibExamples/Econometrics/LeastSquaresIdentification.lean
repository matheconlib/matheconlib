/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib.Identification.Linear
import MathEconLib.Statistics.LinearRegression
import MathEconLibExamples.Econometrics.FrischWaughLovell
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.NormNum

/-!
# Identifying fitted values in a rank-deficient regression

This example uses Sven Hardy Benson's three-observation sample with two copies of the constant
regressor. Its normal equations say that the coefficients sum to four. The coefficient pairs
`(4, 0)` and `(3, 1)` give different second coefficients. The entire fitted vector is
`4 • one`, and a scalar contrast is identified exactly when its two weights agree.
-/

-- The maps are local to this worked example, which has no public declarations.
set_option linter.privateModule false

open MathEconLib.Identification
open MathEconLib.Examples.Econometrics
open MathEconLib.Examples.Econometrics.FWLExamples
open MathEconLib.Statistics
open scoped InnerProductSpace

noncomputable section

/-- The coefficient sum that the sample normal equations constrain. -/
private def coefficientSum : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ

/-- The fitted vector, obtained by scaling the constant regressor by the coefficient sum. -/
private def fittedVector : (ℝ × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight one).comp coefficientSum

private theorem coefficientSum_four_zero : coefficientSum (4, 0) = 4 := by
  norm_num [coefficientSum]

private theorem coefficientSum_three_one : coefficientSum (3, 1) = 4 := by
  norm_num [coefficientSum]

private theorem fittedVector_apply (a b : ℝ) : fittedVector (a, b) = (a + b) • one := rfl

private theorem fittedVector_four_zero : fittedVector (4, 0) = (4 : ℝ) • one := by
  rw [fittedVector_apply, add_zero]

private theorem fittedVector_four_zero_isLeastSquaresCoeff :
    LinearRegression.IsLeastSquaresCoeff fittedVector outcome (4, 0) := by
  rw [LinearRegression.IsLeastSquaresCoeff, Submodule.mem_orthogonal', fittedVector_four_zero]
  rintro _ ⟨⟨a, b⟩, rfl⟩
  have h := (redundant_intercept_coeff_iff 4 0).2 (by norm_num)
  have horth : ⟪outcome - (4 : ℝ) • one, one⟫_ℝ = 0 := by
    simpa [Fintype.sum_sum_type] using h (Sum.inl ())
  rw [fittedVector_apply, inner_smul_right, horth, mul_zero]

private theorem leastSquaresCoeffs_eq_fittedFiber :
    LinearRegression.leastSquaresCoeffs fittedVector outcome =
      fittedVector ⁻¹' {((4 : ℝ) • one)} := by
  ext c
  change LinearRegression.IsLeastSquaresCoeff fittedVector outcome c ↔
    fittedVector c = (4 : ℝ) • one
  constructor
  · intro hc
    exact (LinearRegression.fitted_eq_of_isLeastSquaresCoeff hc
      fittedVector_four_zero_isLeastSquaresCoeff).trans fittedVector_four_zero
  · intro hc
    have h := fittedVector_four_zero_isLeastSquaresCoeff
    unfold LinearRegression.IsLeastSquaresCoeff at h ⊢
    rwa [hc, ← fittedVector_four_zero]

/-- Linear contrasts of the two coefficients. -/
private def coefficientContrast (u v : ℝ) : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
  u • LinearMap.fst ℝ ℝ ℝ + v • LinearMap.snd ℝ ℝ ℝ

private theorem coefficientContrast_apply (u v a b : ℝ) :
    coefficientContrast u v (a, b) = u * a + v * b := rfl

private theorem constantRegressor_ne_zero : one ≠ 0 := by
  intro h
  have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
  norm_num at hi

/-- The observational fiber is exactly the set of least-squares solutions for this sample. -/
example (a b : ℝ) :
    IsLeastSquaresCoeff (Sum.elim (fun _ : Unit ↦ one) (fun _ : Unit ↦ one)) outcome
      (Sum.elim (fun _ ↦ a) (fun _ ↦ b)) ↔ coefficientSum (a, b) = 4 := by
  simpa [coefficientSum] using redundant_intercept_coeff_iff a b

/-- The target gives the fitted values at all three observations. -/
example (a b : ℝ) : fittedVector (a, b) = a • one + b • one := by
  change (a + b) • one = _
  exact add_smul a b one

/-- The normal equations determine the entire fitted vector through its factorization. -/
example : identifiedSet Set.univ coefficientSum fittedVector 4 = {(4 : ℝ) • one} :=
  identifiedSet_eq_singleton_of_comp_eq
    (q := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight one)
    rfl ⟨(4, 0), Set.mem_univ _, coefficientSum_four_zero⟩

/-- Among least-squares solutions, a contrast is identified exactly when its weights agree. -/
example (u v : ℝ) : IsPointIdentified
    (LinearRegression.leastSquaresCoeffs fittedVector outcome)
    fittedVector (coefficientContrast u v) ((4 : ℝ) • one) ↔ u = v := by
  have hm : Set.univ ∩ fittedVector ⁻¹' {((4 : ℝ) • one)} =
      LinearRegression.leastSquaresCoeffs fittedVector outcome ∩
        fittedVector ⁻¹' {((4 : ℝ) • one)} := by
    rw [leastSquaresCoeffs_eq_fittedFiber, Set.univ_inter, Set.inter_self]
  -- Normalize the feasible fibers before using the linear kernel criterion.
  have hsame :
      IsPointIdentified (LinearRegression.leastSquaresCoeffs fittedVector outcome)
          fittedVector (coefficientContrast u v) ((4 : ℝ) • one) ↔
        IsPointIdentified Set.univ fittedVector (coefficientContrast u v) ((4 : ℝ) • one) := by
    unfold IsPointIdentified identifiedSet
    rw [hm]
  rw [hsame, isPointIdentified_linear_iff _ _ _ ⟨(4, 0), fittedVector_four_zero⟩]
  constructor
  · intro h
    have hk : ((1, -1) : ℝ × ℝ) ∈ fittedVector.ker := by
      rw [LinearMap.mem_ker, fittedVector_apply]
      simp
    have hz := LinearMap.mem_ker.mp (h hk)
    rw [coefficientContrast_apply, mul_one, mul_neg_one] at hz
    exact add_neg_eq_zero.mp hz
  · rintro rfl
    rintro ⟨a, b⟩ hk
    rw [LinearMap.mem_ker, fittedVector_apply] at hk
    have hab := (smul_eq_zero.mp hk).resolve_right constantRegressor_ne_zero
    rw [LinearMap.mem_ker, coefficientContrast_apply, ← mul_add, hab, mul_zero]

/-- Two least-squares solutions attain different values of the second coefficient. -/
example : ¬ IsPointIdentified Set.univ coefficientSum Prod.snd 4 :=
  not_isPointIdentified_of_ne (m₁ := (4, 0)) (m₂ := (3, 1)) (Set.mem_univ _)
    coefficientSum_four_zero (Set.mem_univ _) coefficientSum_three_one (by norm_num)
