/-
Copyright (c) 2026 Alexis Akira Toda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexis Akira Toda
-/
module

public import MathEconLib.ForMathlib.LinearAlgebra.Matrix.PerronFrobenius
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# Perron–Frobenius on small examples

* The swap matrix `[[0, 1], [1, 0]]` is irreducible but not primitive (its eigenvalues are
  `1` and `-1`). Perron–Frobenius still applies: the positive eigenvector `(1, 1)` identifies
  its spectral radius as `1`.
* An irreducible stochastic matrix has spectral radius `1` (Toda 2025, Chapter 9).
-/

@[expose] public section

open Matrix

namespace MathEconLibTest.ForMathlib.PerronFrobenius

/-- The swap matrix. -/
def swap : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

theorem swap_isIrreducible : swap.IsIrreducible := by
  have h0 : ∀ i j, 0 ≤ swap i j := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [swap]
  rw [isIrreducible_iff_forall_ne_exists_pow_pos h0]
  intro i j hij
  refine ⟨1, one_pos, ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all [swap]

/-- The swap matrix has spectral radius `1`, read off from its positive eigenvector `(1, 1)`. -/
example : spectralRadius ℂ (swap.map Complex.ofReal) = 1 := by
  have h := swap_isIrreducible.ofReal_eq_spectralRadius_of_nonneg_mulVec_eq_smul
    (v := fun _ => 1) (s := 1) (fun _ => zero_le_one) (fun h => one_ne_zero (congrFun h 0))
    (by ext i; fin_cases i <;> simp [swap, mulVec, dotProduct, Fin.sum_univ_two])
  rw [← h, ENNReal.ofReal_one]

/-- An irreducible matrix whose rows sum to one has spectral radius `1`. -/
example {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {P : Matrix n n ℝ}
    (hP : P.IsIrreducible) (hrow : ∀ i, ∑ j, P i j = 1) :
    spectralRadius ℂ (P.map Complex.ofReal) = 1 := by
  have h := hP.ofReal_eq_spectralRadius_of_nonneg_mulVec_eq_smul
    (v := fun _ => 1) (s := 1) (fun _ => zero_le_one)
    (fun h => one_ne_zero (congrFun h (Classical.arbitrary n)))
    (by ext i; simp [mulVec, dotProduct, hrow i])
  rw [← h, ENNReal.ofReal_one]

/-- Perron's theorem applies to a matrix with positive entries. -/
example : ∃ r : ℝ, 0 < r ∧ spectralRadius ℂ ((!![1, 2; 3, 4] : Matrix (Fin 2) (Fin 2) ℝ).map
    Complex.ofReal) = ENNReal.ofReal r := by
  obtain ⟨r, -, -, hr, -, -, -, -, hρ, -⟩ := perron (A := !![1, 2; 3, 4]) (by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num)
  exact ⟨r, hr, hρ⟩

end MathEconLibTest.ForMathlib.PerronFrobenius
