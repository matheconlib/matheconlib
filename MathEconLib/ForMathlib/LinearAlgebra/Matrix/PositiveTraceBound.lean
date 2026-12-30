/-
Copyright (c) 2026 Sven Hardy Benson (adaptation). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson, anonymous constantterm/gln contributors
-/
/-
Adapted from anonymous constantterm/gln contributors, Apache-2.0:
https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ForMathlib/LinearAlgebra/PositiveForm/Basic.lean
Source blob a0782efb1abac58fcd0e3942576057dda088930b.
Released under Apache 2.0 as described in LICENSE.
Modified: narrow the imports and proof helpers; add nonnegative trace coefficient
for transfer of certified prediction errors.
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.SesquilinearForm.Basic

/-!
# Trace comparison of positive quadratic forms

If the reference form Q is positive definite and the comparison form N is
positive semidefinite, the squared N-size of any vector is bounded by its
squared Q-size times the trace of Q⁻¹N. The trace multiplier is nonnegative.
The hypotheses matter because the matrix inverse is totalized and trace
does not control the top eigenvalue of an indefinite matrix.

The proof uses the native symmetric-form Cauchy–Schwarz theorem and positive
matrix factorization. It imports no donor repository.
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder
namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {Q : Matrix n n ℝ}

omit [DecidableEq n] in
private theorem quadraticCauchySchwarz {P : Matrix n n ℝ} (hP : P.PosSemidef) (u v : n → ℝ) :
    (u ⬝ᵥ P *ᵥ v) ^ 2 ≤ (u ⬝ᵥ P *ᵥ u) * (v ⬝ᵥ P *ᵥ v) := by
  classical
  have symm : P.toBilin'.IsSymm := isSymm_toBilin'_iff_isSymm.2 (by simpa using hP.isHermitian)
  simpa only [toBilin'_apply'] using P.toBilin'.apply_sq_le_of_symm
    (fun w ↦ by simpa [toBilin'_apply'] using hP.dotProduct_mulVec_nonneg w)
    (LinearMap.BilinForm.isSymm_iff.1 symm) u v

private theorem mulVec_inv_mulVec_posDef (hQ : Q.PosDef) (v : n → ℝ) :
    Q *ᵥ Q⁻¹ *ᵥ v = v := by
  rw [mulVec_mulVec, mul_nonsing_inv _ hQ.det_pos.ne'.isUnit, one_mulVec]

private theorem dotProduct_sq_le_inv_mul_posDef (hQ : Q.PosDef) (v x : n → ℝ) :
    (v ⬝ᵥ x) ^ 2 ≤ (v ⬝ᵥ Q⁻¹ *ᵥ v) * (x ⬝ᵥ Q *ᵥ x) := by
  simpa only [mulVec_inv_mulVec_posDef hQ, dotProduct_comm _ v, mul_comm]
    using quadraticCauchySchwarz hQ.posSemidef x (Q⁻¹ *ᵥ v)

omit [DecidableEq n] in
private theorem trace_mul_transpose_mul_rows (P B : Matrix n n ℝ) :
    (P * (Bᵀ * B)).trace = ∑ i, B i ⬝ᵥ P *ᵥ B i := by
  rw [← Matrix.mul_assoc, trace_mul_comm]
  rfl

/-- Trace comparison of a positive definite reference form and a semidefinite comparison form. -/
theorem PosDef.dotProduct_mulVec_le_trace_mul {N : Matrix n n ℝ}
    (hQ : Q.PosDef) (hN : N.PosSemidef) (x : n → ℝ) :
    x ⬝ᵥ N *ᵥ x ≤ (Q⁻¹ * N).trace * (x ⬝ᵥ Q *ᵥ x) := by
  obtain ⟨B, rfl : N = Bᵀ * B⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hN.nonneg
  calc
    x ⬝ᵥ (Bᵀ * B) *ᵥ x = ∑ i, (B i ⬝ᵥ x) ^ 2 := by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      simp only [sq]
      rfl
    _ ≤ ∑ i, (B i ⬝ᵥ Q⁻¹ *ᵥ B i) * (x ⬝ᵥ Q *ᵥ x) := by
      exact Finset.sum_le_sum fun i _ ↦ dotProduct_sq_le_inv_mul_posDef hQ (B i) x
    _ = (Q⁻¹ * (Bᵀ * B)).trace * (x ⬝ᵥ Q *ᵥ x) := by
      rw [← Finset.sum_mul, trace_mul_transpose_mul_rows]

/-- The trace multiplier is nonnegative, so a valid Q-budget may replace the actual Q-size. -/
theorem PosDef.trace_inv_mul_nonneg {N : Matrix n n ℝ}
    (hQ : Q.PosDef) (hN : N.PosSemidef) :
    0 ≤ (Q⁻¹ * N).trace := by
  obtain ⟨B, rfl : N = Bᵀ * B⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hN.nonneg
  rw [trace_mul_transpose_mul_rows]
  exact Finset.sum_nonneg fun i _ ↦ hQ.inv.posSemidef.dotProduct_mulVec_nonneg (B i)

end Matrix
