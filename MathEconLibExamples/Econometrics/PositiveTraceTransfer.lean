/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ForMathlib.LinearAlgebra.Matrix.PositiveTraceBound
public import MathEconLib.Probability.FinDist.Expect

import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Weighted pre/post prediction-error transfer

This is a source-independent bridge for Victor H. Aguiar's #1393
(`b0d97d97748ec30d21a662e2fc362e4e55b80dce`).
His `QuantileCertificate.fit_distance_le_gap` bounds the pre-period weighted squared
distance between candidate and exact-fit predictions by a computable gap.
The theorem below transfers precisely that bound to an arbitrary finite post grid,
provided the pre-period donor Gram is positive definite.

This stronger separation premise is not automatic, particularly with redundant
donors. We do not import the pending #1393 branch or claim a new causal identification
result. The adapter uses MEL's existing FinDist API and the same weighted distance
expression as #1393. Directions on the simplex can in practice be compressed first.

The counterexamples pin the positive-definite and positive-semidefinite assumptions.
-/

@[expose] public noncomputable section

open Matrix MathEconLib.Probability
namespace MathEconLib.Examples.Econometrics.PositiveTraceTransfer

variable {C K L : Type*} [Fintype C] [Fintype K] [Fintype L]
  [DecidableEq C] [DecidableEq K] [DecidableEq L]

/-- Weighted Gram matrix of donor columns on a finite grid. -/
def weightedGram (μ : FinDist K) (z : C → K → ℝ) : Matrix C C ℝ :=
  let A : Matrix K C ℝ := fun k c ↦ z c k
  Aᵀ * Matrix.diagonal μ.pmf * A

omit [Fintype C] [DecidableEq C] in
/-- Probability masses are nonnegative, so every such Gram is semidefinite. -/
theorem weightedGram_posSemidef (μ : FinDist K) (z : C → K → ℝ) :
    (weightedGram μ z).PosSemidef := by
  let A : Matrix K C ℝ := fun k c ↦ z c k
  have h : (Matrix.diagonal μ.pmf).PosSemidef := Matrix.PosSemidef.diagonal μ.nonneg
  change (Aᵀ * Matrix.diagonal μ.pmf * A).PosSemidef
  have ht : Aᴴ = Aᵀ := by
    ext i j
    rfl
  rw [← ht]
  exact h.conjTranspose_mul_mul_same A

omit [DecidableEq C] in
/-- A quadratic form in the weight change is exactly the squared prediction distance.
This uses the existing probability distribution type and its native expectation. -/
theorem weightedGram_distance (μ : FinDist K) (z : C → K → ℝ) (u v : FinDist C) :
    (fun c ↦ u.pmf c - v.pmf c) ⬝ᵥ weightedGram μ z *ᵥ (fun c ↦ u.pmf c - v.pmf c) =
      ∑ k, μ.pmf k * (u.expect (fun c ↦ z c k) - v.expect (fun c ↦ z c k)) ^ 2 := by
  let A : Matrix K C ℝ := fun k c ↦ z c k
  let d : C → ℝ := fun c ↦ u.pmf c - v.pmf c
  have hvec : A *ᵥ d = fun k ↦ u.expect (fun c ↦ z c k) - v.expect (fun c ↦ z c k) := by
    funext k
    simp only [A, d, Matrix.mulVec, dotProduct, FinDist.expect, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro c _ <;> ring
  change d ⬝ᵥ (Aᵀ * Matrix.diagonal μ.pmf * A) *ᵥ d = _
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, hvec]
  simp only [mulVec_diagonal, dotProduct]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Transfer a certified pre-fit gap to an entire weighted post grid.
The reference Gram must be positive definite; post weights are merely probabilities. -/
theorem post_distance_le_trace_gap (μ : FinDist K) (ν : FinDist L) (x : C → K → ℝ)
    (z : C → L → ℝ) (u v : FinDist C)
    (hQ : (weightedGram μ x).PosDef) (gap : ℝ)
    (hgap : ∑ k, μ.pmf k * (u.expect (fun c ↦ x c k) - v.expect (fun c ↦ x c k)) ^ 2 ≤ gap) :
    ∑ l, ν.pmf l * (u.expect (fun c ↦ z c l) - v.expect (fun c ↦ z c l)) ^ 2 ≤
      ((weightedGram μ x)⁻¹ * weightedGram ν z).trace * gap := by
  have hN := weightedGram_posSemidef ν z
  have h := hQ.dotProduct_mulVec_le_trace_mul hN (fun c ↦ u.pmf c - v.pmf c)
  rw [weightedGram_distance ν z u v, weightedGram_distance μ x u v] at h
  exact h.trans (mul_le_mul_of_nonneg_left hgap (hQ.trace_inv_mul_nonneg hN))

/-- PSD reference alone does not suffice, even with PSD comparison.
Lean's total inverse maps this singular reference matrix to zero. -/
theorem singular_reference_fails :
    let q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let n : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
    let x : Fin 2 → ℝ := ![0, 1]
    q.PosSemidef ∧ n.PosSemidef ∧
      ¬ (x ⬝ᵥ n *ᵥ x ≤ (q⁻¹ * n).trace * (x ⬝ᵥ q *ᵥ x)) := by
  dsimp only
  refine ⟨Matrix.PosSemidef.diagonal (by intro i; fin_cases i <;> norm_num),
    Matrix.PosSemidef.diagonal (by intro i; fin_cases i <;> norm_num), ?_⟩
  have hinv : (Matrix.diagonal (![1, 0] : Fin 2 → ℝ))⁻¹ = 0 := by
    apply Matrix.nonsing_inv_apply_not_isUnit
    norm_num [Matrix.det_diagonal, Fin.prod_univ_two]
  rw [hinv]
  norm_num [Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two]

/-- If the comparison matrix is indefinite, trace may be zero even on a
positive comparison direction; a definite reference does not repair that. -/
theorem indefinite_comparison_fails :
    let q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let n : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
    let x : Fin 2 → ℝ := ![1, 0]
    q.PosDef ∧ ¬ n.PosSemidef ∧
      ¬ (x ⬝ᵥ n *ᵥ x ≤ (q⁻¹ * n).trace * (x ⬝ᵥ q *ᵥ x)) := by
  dsimp only
  refine ⟨Matrix.PosDef.one, ?_, ?_⟩
  · intro h
    have hn := h.dotProduct_mulVec_nonneg (![0, 1] : Fin 2 → ℝ)
    norm_num [Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two] at hn
  · norm_num [Matrix.mulVec_diagonal, dotProduct, Matrix.trace, Fin.sum_univ_two]

/-- The trace estimate is attained for a rank-one comparison and matching direction. -/
theorem rank_one_attains :
    let q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let n : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let x : Fin 2 → ℝ := ![1, 0]
    q.PosDef ∧ n.PosSemidef ∧
      x ⬝ᵥ n *ᵥ x = (q⁻¹ * n).trace * (x ⬝ᵥ q *ᵥ x) := by
  dsimp only
  refine ⟨Matrix.PosDef.one, Matrix.PosSemidef.diagonal (by intro i; fin_cases i <;> norm_num), ?_⟩
  norm_num [Matrix.mulVec_diagonal, dotProduct, Matrix.trace, Fin.sum_univ_two]

end MathEconLib.Examples.Econometrics.PositiveTraceTransfer
