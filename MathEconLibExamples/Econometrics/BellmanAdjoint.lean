/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.LinearAlgebra.Matrix.Gershgorin
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Adjoint equations for finite signed Bellman Jacobians

A strict absolute row bound implies existence and uniqueness of the adjoint.
Entries may have either sign. The pullback identity only requires the adjoint
and tangent equations, and does not require the row bound. Identifying these
arrays with derivatives of an economic model is a separate application premise.
-/

@[expose] public section

namespace MathEconLib.Examples.Econometrics.BellmanAdjoint

variable {S : Type*} [Fintype S]

/-- Every absolute row sum is strictly below one. -/
def RowBound (J : S → S → ℝ) : Prop := ∀ i, ∑ j, |J i j| < 1

/-- The transpose fixed-point equation for an adjoint. -/
def IsAdjoint (J : S → S → ℝ) (g lam : S → ℝ) : Prop :=
  ∀ j, lam j = g j + ∑ i, J i j * lam i

private theorem isUnit_resolvent {J : S → S → ℝ} [DecidableEq S] (h : RowBound J) :
    IsUnit (1 - Matrix.of J : Matrix S S ℝ) := by
  let M : Matrix S S ℝ := Matrix.of J
  let A : Matrix S S ℝ := 1 - M
  have hdet : A.det ≠ 0 := by
    apply det_ne_zero_of_sum_row_lt_diag
    intro k
    have hsum : (∑ j ∈ Finset.univ.erase k, ‖A k j‖) =
        (∑ j, |J k j|) - |J k k| := by
      rw [← Finset.sum_erase_eq_sub (Finset.mem_univ k)]
      apply Finset.sum_congr rfl
      intro j hj
      have hjk : k ≠ j := Ne.symm (Finset.ne_of_mem_erase hj)
      simp [A, M, Matrix.sub_apply, hjk, Real.norm_eq_abs]
    rw [hsum]
    have hd : ‖A k k‖ = |1 - J k k| := by simp [A, M, Real.norm_eq_abs]
    rw [hd]
    have habs := le_abs_self (J k k)
    have hdiff := le_abs_self (1 - J k k)
    have hrow := h k
    linarith
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)

/-- The same row bound guarantees a unique forward response to any source. -/
theorem existsUnique_tangent {J : S → S → ℝ} (h : RowBound J) (b : S → ℝ) :
    ∃! dv : S → ℝ, ∀ i, dv i = b i + ∑ j, J i j * dv j := by
  classical
  let A : Matrix S S ℝ := 1 - Matrix.of J
  have hunit : IsUnit A := isUnit_resolvent h
  have heq (dv : S → ℝ) : (∀ i, dv i = b i + ∑ j, J i j * dv j) ↔ A.mulVec dv = b := by
    dsimp only [A]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add, funext_iff]
    rfl
  obtain ⟨dv, hdv⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr hunit) b
  refine ⟨dv, (heq dv).mpr hdv, ?_⟩
  intro other ho
  exact (Matrix.mulVec_injective_iff_isUnit.mpr hunit) (((heq other).mp ho).trans hdv.symm)

/-- A strict absolute row bound guarantees a unique adjoint, including for signed entries. -/
theorem existsUnique_adjoint {J : S → S → ℝ} (h : RowBound J) (g : S → ℝ) :
    ∃! lam, IsAdjoint J g lam := by
  classical
  let M : Matrix S S ℝ := Matrix.of J
  let A : Matrix S S ℝ := 1 - M
  have hunit : IsUnit A.transpose := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    exact isUnit_resolvent h
  have heq (lam : S → ℝ) : IsAdjoint J g lam ↔ A.transpose.mulVec lam = g := by
    dsimp only [A]
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [sub_eq_iff_eq_add, funext_iff]
    rfl
  obtain ⟨lam, hlam⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr hunit) g
  refine ⟨lam, (heq lam).mpr hlam, ?_⟩
  intro other ho
  exact (Matrix.mulVec_injective_iff_isUnit.mpr hunit)
    ((heq other).mp ho |>.trans hlam.symm)

/-- Pairing an adjoint with a tangent transfers the derivative to its source term. -/
theorem pullback {J : S → S → ℝ} {g lam dv b : S → ℝ}
    (ha : IsAdjoint J g lam)
    (ht : ∀ i, dv i = b i + ∑ j, J i j * dv j) :
    ∑ i, g i * dv i = ∑ i, lam i * b i := by
  have hg (i : S) : g i = lam i - ∑ j, J j i * lam j := by
    have := ha i
    linarith
  have hb (i : S) : b i = dv i - ∑ j, J i j * dv j := by
    have := ht i
    linarith
  simp_rw [hg, hb, sub_mul, mul_sub, Finset.sum_sub_distrib,
    Finset.sum_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end MathEconLib.Examples.Econometrics.BellmanAdjoint
