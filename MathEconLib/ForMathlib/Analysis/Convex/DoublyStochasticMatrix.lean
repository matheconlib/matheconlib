/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.Convex.Jensen

import Mathlib.Tactic.Positivity

/-!
# Convex sums under doubly stochastic mixing

A doubly stochastic matrix `A` mixes a vector `x` into `A *ᵥ x`: each coordinate becomes a convex
combination of the coordinates of `x` (the rows sum to one), and every coordinate of `x` is spread
with total weight one (the columns sum to one). For a function `f` convex on a convex set `s`
containing the coordinates of `x`, the mixed vector stays in `s` and the sum of `f` decreases.
Mixing with the uniform matrix replaces every coordinate by the mean, which gives the finite form
of Jensen's inequality for equal weights.

## Main statements

* `mulVec_apply_mem_of_mem_doublyStochastic`: mixing keeps the coordinates in a convex set.
* `ConvexOn.sum_map_mulVec_le`: `∑ i, f ((A *ᵥ x) i) ≤ ∑ i, f (x i)`.
* `uniform_mem_doublyStochastic`: the matrix with all entries `(card n)⁻¹` is doubly stochastic.
* `ConvexOn.card_mul_map_sum_div_card_le`: `card n * f ((∑ i, x i) / card n) ≤ ∑ i, f (x i)`.

## Tags

doubly stochastic matrix, convex function, Jensen's inequality, majorization
-/

@[expose] public section

open Finset Matrix

variable {𝕜 n : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [Fintype n]
  {s : Set 𝕜} {x : n → 𝕜}

theorem mulVec_apply_mem_of_mem_doublyStochastic [DecidableEq n] {A : Matrix n n 𝕜}
    (hs : Convex 𝕜 s) (hA : A ∈ doublyStochastic 𝕜 n) (hx : ∀ i, x i ∈ s) (i : n) :
    (A *ᵥ x) i ∈ s := by
  simpa [mulVec, dotProduct] using hs.sum_mem (t := univ) (w := A i)
    (fun _ _ ↦ nonneg_of_mem_doublyStochastic hA) (sum_row_of_mem_doublyStochastic hA i)
    fun j _ ↦ hx j

theorem ConvexOn.sum_map_mulVec_le [DecidableEq n] {A : Matrix n n 𝕜} {f : 𝕜 → 𝕜}
    (hf : ConvexOn 𝕜 s f) (hA : A ∈ doublyStochastic 𝕜 n) (hx : ∀ i, x i ∈ s) :
    ∑ i, f ((A *ᵥ x) i) ≤ ∑ i, f (x i) := by
  calc ∑ i, f ((A *ᵥ x) i) ≤ ∑ i, ∑ j, A i j * f (x j) := Finset.sum_le_sum fun i _ ↦ by
        simpa [mulVec, dotProduct] using hf.map_sum_le (t := univ) (w := A i) (p := x)
          (fun _ _ ↦ nonneg_of_mem_doublyStochastic hA) (sum_row_of_mem_doublyStochastic hA i)
          fun j _ ↦ hx j
    _ = ∑ j, f (x j) := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, sum_col_of_mem_doublyStochastic hA, one_mul]

theorem uniform_mem_doublyStochastic [DecidableEq n] [Nonempty n] :
    Matrix.of (fun _ _ ↦ (Fintype.card n : 𝕜)⁻¹) ∈ doublyStochastic 𝕜 n := by
  have hn : (Fintype.card n : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine mem_doublyStochastic_iff_sum.2 ⟨fun _ _ ↦ by simp [inv_nonneg], fun _ ↦ ?_, fun _ ↦ ?_⟩ <;>
    simp [hn]

theorem ConvexOn.card_mul_map_sum_div_card_le [Nonempty n] {f : 𝕜 → 𝕜} (hf : ConvexOn 𝕜 s f)
    (hx : ∀ i, x i ∈ s) :
    Fintype.card n * f ((∑ i, x i) / Fintype.card n) ≤ ∑ i, f (x i) := by
  classical
  have e : ∀ i, ((Matrix.of fun (_ _ : n) ↦ (Fintype.card n : 𝕜)⁻¹) *ᵥ x) i =
      (∑ i, x i) / Fintype.card n := fun _ ↦ by
    simp [mulVec, dotProduct, ← Finset.mul_sum, div_eq_inv_mul]
  have h := hf.sum_map_mulVec_le uniform_mem_doublyStochastic hx
  simp only [e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact h
