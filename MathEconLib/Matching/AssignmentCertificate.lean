/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
-/
module

public import MathEconLib.ForMathlib.Data.PartialMatching
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Optimality certificates for weighted partial assignments

A nonnegative rent on each side bounds the value of every partial assignment
whose matched edges are covered. If a feasible assignment attains equality on
its edges and leaves only zero-rent endpoints idle, it maximizes total value.
The allowed graph need not be complete, and outputs can be negative.

This is the weak-duality direction of the assignment argument. No existence of
supporting prices is assumed for the upper bound or proved here. For background,
see Shapley and Shubik (1971), *The assignment game I: The core*, International
Journal of Game Theory 1, 111–130, [DOI](https://doi.org/10.1007/BF01753437).
-/

public section

open Finset

namespace MathEconLib.Matching.AssignmentCertificate

variable {W J : Type*} [Fintype W] [Fintype J]

open Classical in
/-- On a partial matching, a worker or job rent is paid at most once. -/
theorem sum_rents_eq (μ : W ≃. J) (u : W → ℝ) (v : J → ℝ) :
    (∑ e ∈ μ.graph.toFinset, (u e.1 + v e.2)) =
    (∑ i ∈ μ.graph.toFinset.image Prod.fst, u i) +
      ∑ j ∈ μ.graph.toFinset.image Prod.snd, v j := by
  rw [sum_add_distrib, sum_image, sum_image]
  · intro a ha b hb hab
    exact Prod.ext (μ.graph_leftUnique (Set.mem_toFinset.mp ha)
      (by rw [hab]; exact Set.mem_toFinset.mp hb)) hab
  · intro a ha b hb hab
    exact Prod.ext hab (μ.graph_rightUnique (Set.mem_toFinset.mp ha)
      (by rw [hab]; exact Set.mem_toFinset.mp hb))

open Classical in
/-- Nonnegative rents covering productivity on every feasible edge
    bound the revenue of every matching supported by those edges. -/
theorem upper (μ : W ≃. J) (p : W × J → ℝ) (u : W → ℝ) (v : J → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (cover : ∀ e ∈ μ.graph, p e ≤ u e.1 + v e.2) :
    (∑ e ∈ μ.graph.toFinset, p e) ≤ (∑ i, u i) + ∑ j, v j := by
  calc
    _ ≤ ∑ e ∈ μ.graph.toFinset, (u e.1 + v e.2) :=
      sum_le_sum fun e he ↦ cover e (Set.mem_toFinset.mp he)
    _ ≤ _ := by
      rw [sum_rents_eq]
      exact add_le_add (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ ↦ hu i))
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ ↦ hv j))

open Classical in
/-- If matched edges are tight and idle agents earn zero, the matching
    beats every alternative in a possibly incomplete bipartite market. -/
theorem optimal (μ : W ≃. J) (E : Set (W × J)) (p : W × J → ℝ)
    (u : W → ℝ) (v : J → ℝ) (feas : μ.graph ⊆ E)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (cover : ∀ e ∈ E, p e ≤ u e.1 + v e.2)
    (tight : ∀ e ∈ μ.graph, p e = u e.1 + v e.2)
    (idleW : ∀ i, μ i = none → u i = 0)
    (idleJ : ∀ j, μ.symm j = none → v j = 0) :
    μ.graph ⊆ E ∧ ∀ ν : W ≃. J, ν.graph ⊆ E →
      (∑ e ∈ ν.graph.toFinset, p e) ≤ ∑ e ∈ μ.graph.toFinset, p e := by
  refine ⟨feas, fun ν hν ↦ ?_⟩
  have hw : (∑ i ∈ μ.graph.toFinset.image Prod.fst, u i) = ∑ i, u i := by
    apply sum_subset (subset_univ _)
    intro i _ hi
    apply idleW
    cases h : μ i with
    | none => rfl
    | some j => exact (hi (mem_image.mpr ⟨(i, j), Set.mem_toFinset.mpr
        (PEquiv.mem_graph.mpr h), rfl⟩)).elim
  have hj : (∑ j ∈ μ.graph.toFinset.image Prod.snd, v j) = ∑ j, v j := by
    apply sum_subset (subset_univ _)
    intro j _ hj
    apply idleJ
    cases h : μ.symm j with
    | none => rfl
    | some i => exact (hj (mem_image.mpr ⟨(i, j), Set.mem_toFinset.mpr
        (PEquiv.mem_graph_symm.mpr h), rfl⟩)).elim
  calc
    _ ≤ (∑ i, u i) + ∑ j, v j := upper ν p u v hu hv (fun e he ↦ cover e (hν he))
    _ = ∑ e ∈ μ.graph.toFinset, (u e.1 + v e.2) := by rw [sum_rents_eq, hw, hj]
    _ = _ := sum_congr rfl fun e he ↦ (tight e (Set.mem_toFinset.mp he)).symm

end MathEconLib.Matching.AssignmentCertificate
