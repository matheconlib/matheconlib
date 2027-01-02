/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.AssetPricing.PortfolioAllocation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

/-!
# Propagated risk in linear input-output accounts

A vector of state-contingent primitive demand or input requirements propagates
through a supplied finite linear map. Its covariance matrix transforms by
congruence, using the covariance already defined in PortfolioAllocation.
For an invertible Leontief balance, that map is the actual inverse
`(1 - A)⁻¹`; primary requirements compose with it. The covariance identity
itself is algebraic and does not require nonnegativity or an inverse.

This is a finite input-output client of the merged payoff algebra in
[#1297](https://github.com/matheconlib/matheconlib/pull/1297).
A prospective receiving client is the supplied impact table in
[#1525](https://github.com/matheconlib/matheconlib/pull/1525).
We do not import that draft or duplicate the productivity theory in #1410.
A singular matrix inverse is total in Lean, so the balance theorem explicitly
requires invertibility. No equilibrium, productivity, or historical priority
claim is made for the classical covariance transformation.
-/

@[expose] public noncomputable section

open BigOperators Matrix MathEconLib.Probability
open MathEconLibExamples.PortfolioAllocation

namespace MathEconLibExamples.LeontiefRisk

variable {Ω I J : Type*} [Fintype I]

/-- State-contingent requirements in each row of a supplied linear map. -/
def rowExposure (L : Matrix J I ℝ) (x : I → Ω → ℝ) (j : J) : Ω → ℝ :=
  ∑ i, L j i • x i

/-- At a specified state, the exposure is the actual matrix-vector product. -/
theorem rowExposure_apply (L : Matrix J I ℝ) (x : I → Ω → ℝ) (j : J) (ω : Ω) :
    rowExposure L x j ω = (L *ᵥ fun i ↦ x i ω) j := by
  simp only [rowExposure, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec_apply_eq_sum]

/-- Composing requirement maps propagates through the intermediate accounts. -/
theorem rowExposure_comp {R : Type*} [Fintype J] (B : Matrix R J ℝ)
    (L : Matrix J I ℝ) (x : I → Ω → ℝ) :
    rowExposure (B * L) x = rowExposure B (rowExposure L x) := by
  funext r ω
  rw [rowExposure_apply, rowExposure_apply]
  have he : (fun j ↦ rowExposure L x j ω) = L *ᵥ fun i ↦ x i ω := by
    funext j
    exact rowExposure_apply L x j ω
  rw [he, mulVec_mulVec]

variable [Fintype Ω] (π : FinDist Ω)

/-- A matrix of the existing scalar covariances, not a new covariance notion. -/
def covTable (x : I → Ω → ℝ) : Matrix I I ℝ :=
  fun i j ↦ cov π (x i) (x j)

/-- Mean demand propagates through the same map as realized demand. -/
theorem mean_rowExposure (L : Matrix J I ℝ) (x : I → Ω → ℝ) (j : J) :
    mean π (rowExposure L x j) = (L *ᵥ fun i ↦ mean π (x i)) j := by
  simp only [rowExposure, map_sum, map_smul, smul_eq_mul, Matrix.mulVec_apply_eq_sum]

private theorem cov_row_left (L : Matrix J I ℝ) (x : I → Ω → ℝ)
    (j : J) (y : Ω → ℝ) :
    cov π (rowExposure L x j) y = ∑ i, L j i * cov π (x i) y := by
  rw [cov_comm π (rowExposure L x j) y]
  simp only [rowExposure, map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [cov_comm π y (x i)]

/-- The actual propagated covariance matrix is the congruence transform of
primitive covariance. The proof uses both slots of the existing scalar covariance. -/
theorem covariance_transform (L : Matrix J I ℝ) (x : I → Ω → ℝ) :
    (fun j k ↦ cov π (rowExposure L x j) (rowExposure L x k) : Matrix J J ℝ) =
      L * covTable π x * Lᵀ := by
  ext j k
  rw [cov_row_left]
  simp only [rowExposure, map_sum, map_smul, smul_eq_mul, covTable,
    Matrix.mul_apply, Matrix.transpose_apply]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro s _
  ring

/-- The diagonal of the propagated covariance is the actual output variance. -/
theorem variance_transform (L : Matrix J I ℝ) (x : I → Ω → ℝ) (j : J) :
    π.expect (fun ω ↦ (rowExposure L x j ω - π.expect (rowExposure L x j))^2) =
      (L * covTable π x * Lᵀ) j j := by
  rw [← variance_eq π]
  exact congrFun (congrFun (covariance_transform π L x) j) j

variable [DecidableEq I]

omit [Fintype Ω] in
/-- With an invertible balance, realized gross output satisfies the actual
input-output balance at every state, not only in expectation. -/
theorem leontief_balance (A : Matrix I I ℝ) (hu : IsUnit (1 - A))
    (x : I → Ω → ℝ) (ω : Ω) :
    (fun i ↦ rowExposure (1 - A)⁻¹ x i ω) =
      A *ᵥ (fun i ↦ rowExposure (1 - A)⁻¹ x i ω) + fun i ↦ x i ω := by
  have he : (fun i ↦ rowExposure (1 - A)⁻¹ x i ω) = (1 - A)⁻¹ *ᵥ fun i ↦ x i ω := by
    funext i
    exact rowExposure_apply (1 - A)⁻¹ x i ω
  have h : (1 - A) *ᵥ (fun i ↦ rowExposure (1 - A)⁻¹ x i ω) = fun i ↦ x i ω := by
    rw [he, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu), one_mulVec]
  rwa [sub_mulVec, one_mulVec, sub_eq_iff_eq_add'] at h

/-- Actual balance and output covariance under the same invertible technology. -/
theorem leontief_covariance (A : Matrix I I ℝ) (hu : IsUnit (1 - A))
    (x : I → Ω → ℝ) :
    (∀ ω, (fun i ↦ rowExposure (1 - A)⁻¹ x i ω) =
      A *ᵥ (fun i ↦ rowExposure (1 - A)⁻¹ x i ω) + fun i ↦ x i ω) ∧
    (fun j k ↦ cov π (rowExposure (1 - A)⁻¹ x j)
      (rowExposure (1 - A)⁻¹ x k) : Matrix I I ℝ) =
      (1 - A)⁻¹ * covTable π x * ((1 - A)⁻¹)ᵀ :=
  ⟨leontief_balance A hu x, covariance_transform π (1 - A)⁻¹ x⟩

/-- Primary resource risk uses the composed requirement map. Interpret this
as realized production requirements under the invertible balance above. -/
theorem resource_covariance (A : Matrix I I ℝ) (B : Matrix J I ℝ) (x : I → Ω → ℝ) :
    (fun j k ↦ cov π (rowExposure B (rowExposure (1 - A)⁻¹ x) j)
      (rowExposure B (rowExposure (1 - A)⁻¹ x) k) : Matrix J J ℝ) =
      (B * (1 - A)⁻¹) * covTable π x * (B * (1 - A)⁻¹)ᵀ := by
  rw [← rowExposure_comp B (1 - A)⁻¹ x]
  exact covariance_transform π (B * (1 - A)⁻¹) x

end MathEconLibExamples.LeontiefRisk
