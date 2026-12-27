/-
Copyright (c) 2026 Victor H. Aguiar, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar, Bo Cowgill
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Finite simplex weights in the ambient vector space

The vectors of nonnegative real coordinates summing to one form the range of the
weight map of Mathlib's standard simplex. This range is compact and convex.
-/

public section

open scoped BigOperators

namespace MathEconLib

variable {ι : Type*} [Fintype ι]

/-- Nonnegative vectors summing to one are exactly the standard simplex weight vectors. -/
theorem setOf_nonneg_sum_eq_one_eq_range_stdSimplex_weights :
    {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} =
      Set.range (fun x : Convexity.StdSimplex ℝ ι ↦ (x.weights : ι → ℝ)) := by
  rw [Convexity.StdSimplex.range_toFun_comp_weights]
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]

/-- The finite real simplex is compact in the ambient space. -/
theorem isCompact_nonneg_sum_eq_one :
    IsCompact {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} := by
  rw [setOf_nonneg_sum_eq_one_eq_range_stdSimplex_weights]
  exact isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).continuous

/-- The finite real simplex is convex in the ambient space. -/
theorem convex_nonneg_sum_eq_one :
    Convex ℝ {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} := by
  rw [setOf_nonneg_sum_eq_one_eq_range_stdSimplex_weights]
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ a b ha hb hab
  exact ⟨Convexity.convexCombPair a b ha hb hab p q, by
    simp only [Convexity.StdSimplex.weights_convexCombPair, Finsupp.coe_add, Finsupp.coe_smul]⟩

end MathEconLib
