/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Statistics.Subsampling.Blocks

/-!
# Balanced averages from column permutations

Every column permutes the same finite list of block statistics. Consequently the
average over all rows and columns equals the original list average. Pairwise zero
covariance within each row then supplies the block variance bound. No independence
between rows or reduction from permutations to unordered subsets is asserted.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace MathEconLib.Statistics.Subsampling.Reindex

/-- Column permutations make the grand average exactly the original list average. -/
theorem balanced_average_eq {ρ κ : Type*} [Fintype ρ] [Fintype κ] [Nonempty κ]
    (e : κ → (ρ ≃ ρ)) (x : ρ → ℝ) :
    (∑ r, x r) / Fintype.card ρ =
      (∑ r, (∑ i, x (e i r)) / Fintype.card κ) / Fintype.card ρ := by
  classical
  have hκ : (Fintype.card κ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  congr 1
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [Equiv.sum_comp]
  simp [hκ]

/-- The same balanced identity for random variables, pointwise in the outcome. -/
theorem balanced_identity {Ω ρ κ : Type*} [Fintype ρ] [Fintype κ] [Nonempty κ]
    (e : κ → (ρ ≃ ρ)) (X : ρ → Ω → ℝ) :
    (fun ω => (∑ r, X r ω) / Fintype.card ρ) =
      (fun ω => (∑ r, (∑ i, X (e i r) ω) / Fintype.card κ) / Fintype.card ρ) := by
  funext ω
  exact balanced_average_eq e (fun r => X r ω)

/-- A column-permutation representation with K uncorrelated positions per row
bounds the variance of the original average by `1/K`. Arbitrary dependence across
rows is permitted. The explicit within-row covariance premise is the only
consequence of distinct disjoint positions needed here. -/
theorem variance_reindexed_average_le {Ω ρ κ : Type*} [MeasurableSpace Ω]
    [Fintype ρ] [Nonempty ρ] [Fintype κ] [Nonempty κ]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (e : κ → (ρ ≃ ρ)) (X : ρ → Ω → ℝ)
    (hX : ∀ r, MemLp (X r) 2 μ)
    (hzero : ∀ r i j, i ≠ j → covariance (X (e i r)) (X (e j r)) μ = 0)
    (hvar : ∀ r, variance (X r) μ ≤ 1) :
    variance (fun ω => (∑ r, X r ω) / Fintype.card ρ) μ ≤
      1 / (Fintype.card κ : ℝ) :=
  Blocks.variance_le_of_balanced_identity μ (fun r i => X (e i r))
    (fun ω => (∑ r, X r ω) / Fintype.card ρ) (balanced_identity e X)
    (fun r i => hX (e i r)) hzero (fun r i => hvar (e i r))

end MathEconLib.Statistics.Subsampling.Reindex
