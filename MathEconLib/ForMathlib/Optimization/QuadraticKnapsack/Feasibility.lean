/-
Copyright (c) 2026 Sven Hardy Benson, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson, Bo Cowgill
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic

/-!
# Feasibility of capped finite allocations

An allocation has nonnegative coordinates bounded by the given caps and sums to the target.
Feasibility is equivalent to nonnegative caps and a target between zero and total capacity.
For positive total capacity, scaling the caps by the target divided by capacity gives a
feasible allocation.
-/

@[expose] public section

namespace QuadraticKnapsack

open Finset

variable {ι : Type*} [Fintype ι]

/-- An allocation `v` is feasible for caps `c` and target `X` if it is nonnegative, respects
every cap, and sums to `X`. -/
def IsFeasible (c : ι → ℝ) (X : ℝ) (v : ι → ℝ) : Prop :=
  (∀ k, 0 ≤ v k) ∧ (∀ k, v k ≤ c k) ∧ ∑ k, v k = X

/-- **Feasibility.** A feasible allocation exists iff the caps are nonnegative and
`0 ≤ X ≤ ∑ k, c k`. -/
theorem exists_isFeasible_iff {c : ι → ℝ} {X : ℝ} :
    (∃ v, IsFeasible c X v) ↔ (∀ k, 0 ≤ c k) ∧ 0 ≤ X ∧ X ≤ ∑ k, c k := by
  constructor
  · rintro ⟨v, hv₀, hvc, hvX⟩
    refine ⟨fun k ↦ (hv₀ k).trans (hvc k), ?_, ?_⟩
    · rw [← hvX]
      exact Finset.sum_nonneg fun k _ ↦ hv₀ k
    · rw [← hvX]
      exact Finset.sum_le_sum fun k _ ↦ hvc k
  · rintro ⟨hc, hX₀, hX⟩
    rcases eq_or_lt_of_le (Finset.sum_nonneg fun k _ ↦ hc k) with hzero | hpos
    · have hXzero : X = 0 := le_antisymm (hX.trans_eq hzero.symm) hX₀
      exact ⟨fun _ ↦ 0, fun _ ↦ le_rfl, hc, by simp [hXzero]⟩
    · have hscale : X / (∑ k, c k) ≤ 1 := by
        rw [div_le_iff₀ hpos, one_mul]
        exact hX
      refine ⟨fun k ↦ X / (∑ j, c j) * c k, fun k ↦ ?_, fun k ↦ ?_, ?_⟩
      · exact mul_nonneg (div_nonneg hX₀ hpos.le) (hc k)
      · exact mul_le_of_le_one_left (hc k) hscale
      · rw [← Finset.mul_sum, div_mul_cancel₀ _ hpos.ne']

/-- With target `0`, the zero allocation is the only feasible one. -/
theorem IsFeasible.eq_zero {c v : ι → ℝ} (hv : IsFeasible c 0 v) : v = 0 := by
  funext k
  have h := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hv.1 j).mp hv.2.2 k (Finset.mem_univ k)
  simpa using h

/-- With target equal to total capacity, the caps are the only feasible allocation. -/
theorem IsFeasible.eq_cap {c v : ι → ℝ} (hv : IsFeasible c (∑ k, c k) v) : v = c := by
  funext k
  have hsum : ∑ j, (c j - v j) = 0 := by
    rw [Finset.sum_sub_distrib, hv.2.2, sub_self]
  have h := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr (hv.2.1 j)).mp hsum k
    (Finset.mem_univ k)
  exact (sub_eq_zero.mp h).symm

end QuadraticKnapsack
