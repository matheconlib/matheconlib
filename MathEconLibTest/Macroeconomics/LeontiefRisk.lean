/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Macroeconomics.LeontiefRisk
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A same-mean, same-marginal-variance procurement reversal -/

open BigOperators Matrix
open MathEconLib.Probability MathEconLibExamples.PortfolioAllocation
open MathEconLibExamples.LeontiefRisk

namespace MathEconLibTest.LeontiefRisk

@[expose] public noncomputable section

/-- Sector one requires half a unit of sector-zero input per unit of output,
in the column convention of `x = Ax + d`. -/
def tech : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1/2 else 0

/-- Its exact inverse requirement map. -/
def inverseTable : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then 1/2 else 0

theorem inverse_certificate : (1 - tech) * inverseTable = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [tech, inverseTable, Matrix.mul_apply, Matrix.one_apply,
      Matrix.sub_apply, Fin.sum_univ_two]

theorem actual_inverse : (1 - tech)⁻¹ = inverseTable :=
  Matrix.inv_eq_right_inv inverse_certificate

theorem tech_invertible : IsUnit (1 - tech) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (Matrix.isUnit_det_of_right_inverse inverse_certificate)

/-- Symmetric common primitive shock. -/
def prior : FinDist Bool :=
  FinDist.mixture (⟨1/2, by constructor <;> norm_num⟩ : unitInterval)
    (FinDist.pure true) (FinDist.pure false)

def shock (s : Bool) : ℝ := if s then 1 else -1

def oldDemand (i : Fin 2) (s : Bool) : ℝ :=
  if i = 0 then 3 + shock s else 3 - shock s

def newDemand (_ : Fin 2) (s : Bool) : ℝ := 3 + shock s

theorem demand_nonneg (i : Fin 2) (s : Bool) :
    0 ≤ oldDemand i s ∧ 0 ≤ newDemand i s := by
  fin_cases i <;> cases s <;> norm_num [oldDemand, newDemand, shock]

/-- Both final-demand components preserve mean three and variance one. -/
theorem unchanged_marginals (i : Fin 2) :
    mean prior (oldDemand i) = 3 ∧ mean prior (newDemand i) = 3 ∧
    cov prior (oldDemand i) (oldDemand i) = 1 ∧
    cov prior (newDemand i) (newDemand i) = 1 := by
  fin_cases i <;>
    norm_num [mean, cov, prior, FinDist.expect_mixture, FinDist.expect_pure,
      smul_eq_mul, oldDemand, newDemand, shock]

/-- Only the cross-covariance changes, from anticorrelation to common shock. -/
theorem changed_covariance :
    cov prior (oldDemand 0) (oldDemand 1) = -1 ∧
    cov prior (newDemand 0) (newDemand 1) = 1 := by
  norm_num [mean, cov, prior, FinDist.expect_mixture, FinDist.expect_pure,
    smul_eq_mul, oldDemand, newDemand, shock]

theorem old_output_zero :
    rowExposure (1 - tech)⁻¹ oldDemand 0 = fun s ↦ 9/2 + shock s / 2 := by
  rw [actual_inverse]
  funext s
  rw [rowExposure_apply]
  norm_num [Matrix.mulVec_apply_eq_sum, inverseTable, oldDemand, Fin.sum_univ_two]
  ring

theorem new_output_zero :
    rowExposure (1 - tech)⁻¹ newDemand 0 = fun s ↦ 9/2 + 3 * shock s / 2 := by
  rw [actual_inverse]
  funext s
  rw [rowExposure_apply]
  norm_num [Matrix.mulVec_apply_eq_sum, inverseTable, newDemand, Fin.sum_univ_two]
  ring

/-- Both propagated sector-zero means remain nine halves. Its variance,
however, increases by two units. Positive demand and an actual inverse are
checked, so this is not a hypothetical covariance matrix comparison. -/
theorem actual_risk_reversal :
    mean prior (rowExposure (1 - tech)⁻¹ oldDemand 0) = 9/2 ∧
    mean prior (rowExposure (1 - tech)⁻¹ newDemand 0) = 9/2 ∧
    cov prior (rowExposure (1 - tech)⁻¹ oldDemand 0)
      (rowExposure (1 - tech)⁻¹ oldDemand 0) = 1/4 ∧
    cov prior (rowExposure (1 - tech)⁻¹ newDemand 0)
      (rowExposure (1 - tech)⁻¹ newDemand 0) = 9/4 := by
  rw [old_output_zero, new_output_zero]
  norm_num [mean, cov, prior, FinDist.expect_mixture, FinDist.expect_pure,
    smul_eq_mul, shock]

/-- Both experiments obey the same actual input-output balance. -/
theorem old_balance (s : Bool) :
    (fun i ↦ rowExposure (1 - tech)⁻¹ oldDemand i s) =
      tech *ᵥ (fun i ↦ rowExposure (1 - tech)⁻¹ oldDemand i s) + fun i ↦ oldDemand i s :=
  leontief_balance tech tech_invertible oldDemand s

theorem new_balance (s : Bool) :
    (fun i ↦ rowExposure (1 - tech)⁻¹ newDemand i s) =
      tech *ᵥ (fun i ↦ rowExposure (1 - tech)⁻¹ newDemand i s) + fun i ↦ newDemand i s :=
  leontief_balance tech tech_invertible newDemand s

end

end MathEconLibTest.LeontiefRisk
