/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib.Identification.Linear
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

/-- The weights on the two copies of the same regressor must agree for identification. -/
example (u v : ℝ) :
    IsPointIdentified Set.univ coefficientSum (fun c ↦ u * c.1 + v * c.2) 4 ↔ u = v := by
  rw [isPointIdentified_iff]
  constructor
  · rintro ⟨c, _, _, hu⟩
    have h := (hu (4, 0) (Set.mem_univ _) coefficientSum_four_zero).trans
      (hu (3, 1) (Set.mem_univ _) coefficientSum_three_one).symm
    dsimp at h
    linarith
  · rintro rfl
    refine ⟨(4, 0), Set.mem_univ _, coefficientSum_four_zero, fun c _ hc ↦ ?_⟩
    change c.1 + c.2 = 4 at hc
    simp only [mul_zero, add_zero, ← mul_add, hc]

/-- Two least-squares solutions attain different values of the second coefficient. -/
example : ¬ IsPointIdentified Set.univ coefficientSum Prod.snd 4 :=
  not_isPointIdentified_of_ne (m₁ := (4, 0)) (m₂ := (3, 1)) (Set.mem_univ _)
    coefficientSum_four_zero (Set.mem_univ _) coefficientSum_three_one (by norm_num)
