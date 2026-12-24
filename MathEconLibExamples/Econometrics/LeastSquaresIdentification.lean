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
`(4, 0)` and `(3, 1)` give different second coefficients, while the entire fitted vector is fixed.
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

/-- The observational fiber is exactly the set of least-squares solutions for this sample. -/
example (a b : ℝ) :
    IsLeastSquaresCoeff (Sum.elim (fun _ : Unit ↦ one) (fun _ : Unit ↦ one)) outcome
      (Sum.elim (fun _ ↦ a) (fun _ ↦ b)) ↔ coefficientSum (a, b) = 4 := by
  simpa [coefficientSum] using redundant_intercept_coeff_iff a b

/-- The target gives the fitted values at all three observations. -/
example (a b : ℝ) : fittedVector (a, b) = a • one + b • one := by
  change (a + b) • one = _
  exact add_smul a b one

/-- The entire fitted vector is point identified by the normal equations. -/
example : IsPointIdentified Set.univ coefficientSum fittedVector 4 := by
  have feasible : ∃ c, coefficientSum c = 4 := ⟨(4, 0), by norm_num [coefficientSum]⟩
  apply (isPointIdentified_linear_iff coefficientSum fittedVector 4 feasible).mpr
  exact LinearMap.ker_le_ker_comp _ _

/-- Two least-squares solutions attain different values of the second coefficient. -/
example : ¬ IsPointIdentified Set.univ coefficientSum Prod.snd 4 :=
  not_isPointIdentified_of_ne (m₁ := (4, 0)) (m₂ := (3, 1)) (Set.mem_univ _)
    (by norm_num [coefficientSum]) (Set.mem_univ _) (by norm_num [coefficientSum]) (by norm_num)
