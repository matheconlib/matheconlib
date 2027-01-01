/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Firm
public import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Aggregating competitive firms

At one linear price, independent production decisions decentralize profit maximization
on the Minkowski sum of the firms' production sets. This is the supply identity and the
attained-profit case of [Proposition 5.E.1, p. 148, in Mas-Colell, Whinston and Green (1995),
*Microeconomic Theory*](https://archive.org/details/microeconomic-theory-mas-colell-whinston-green-1995).
The book states the identity for strictly positive commodity prices; here the supply identity
holds at any linear price, and the profit statement covers attained profits. No convexity or
topology is required.
-/

public section

namespace MathEconLib.Firm

open scoped Pointwise

variable {I E : Type*} [Fintype I] [AddCommGroup E] [Module ℝ E]
    {q : E →ₗ[ℝ] ℝ} {Y : I → Set E}

/-- Every feasible decomposition of an optimal aggregate output is individually optimal.
Feasibility of the proposed decomposition matters even when the sum itself is feasible. -/
theorem sum_mem_profitMaximizers_iff {y : I → E} (hy : ∀ i, y i ∈ Y i) :
    (∑ i, y i) ∈ profitMaximizers q (∑ i, Y i) ↔ ∀ i, y i ∈ profitMaximizers q (Y i) := by
  classical
  rw [mem_profitMaximizers_iff]
  constructor
  · intro h i
    refine mem_profitMaximizers_iff.2 ⟨hy i, ?_⟩
    intro z hz
    have hdev : ∀ j, Function.update y i z j ∈ Y j :=
      (Function.forall_update_iff y fun j w ↦ w ∈ Y j).2 ⟨hz, fun j _ ↦ hy j⟩
    have hle := h.2 ((Set.mem_fintype_sum Y _).2 ⟨_, hdev, rfl⟩)
    change q (∑ j, Function.update y i z j) ≤ q (∑ j, y j) at hle
    have hsplit := Finset.sum_update_of_mem (Finset.mem_univ i) y (y i)
    rw [Function.update_eq_self] at hsplit
    rw [Finset.sum_update_of_mem (Finset.mem_univ i), hsplit, map_add, map_add] at hle
    exact le_of_add_le_add_right hle
  · intro h
    refine ⟨(Set.mem_fintype_sum Y _).2 ⟨y, hy, rfl⟩, ?_⟩
    intro z hz
    obtain ⟨x, hx, rfl⟩ := (Set.mem_fintype_sum Y z).1 hz
    change q (∑ i, x i) ≤ q (∑ i, y i)
    rw [map_sum, map_sum]
    exact Finset.sum_le_sum fun i _ ↦ (mem_profitMaximizers_iff.1 (h i)).2 (hx i)

/-- Industry supply is the Minkowski sum of individual supply correspondences.
This identity also covers technologies on which a maximum fails to exist. -/
theorem profitMaximizers_sum (q : E →ₗ[ℝ] ℝ) (Y : I → Set E) :
    profitMaximizers q (∑ i, Y i) = ∑ i, profitMaximizers q (Y i) := by
  ext z
  rw [Set.mem_fintype_sum]
  constructor
  · intro hz
    obtain ⟨y, hy, rfl⟩ := (Set.mem_fintype_sum Y z).1 (mem_profitMaximizers_iff.1 hz).1
    exact ⟨y, (sum_mem_profitMaximizers_iff hy).1 hz, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact (sum_mem_profitMaximizers_iff fun i ↦ (mem_profitMaximizers_iff.1 (hy i)).1).2 hy

/-- When firms attain their profits at a common price, industry profit is their sum. -/
theorem AttainsProfit.sum {v : I → ℝ} (h : ∀ i, AttainsProfit q (Y i) (v i)) :
    AttainsProfit q (∑ i, Y i) (∑ i, v i) := by
  choose y hy hv using h
  refine ⟨∑ i, y i, ?_, ?_⟩
  · rw [profitMaximizers_sum, Set.mem_fintype_sum]
    exact ⟨y, hy, rfl⟩
  · rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hv i

end MathEconLib.Firm
