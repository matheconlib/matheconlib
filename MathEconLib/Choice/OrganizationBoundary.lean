/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Choice.Maximizers
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Real.Basic

import Mathlib.Tactic.Ring

/-!
# Organization boundaries with pairwise transaction costs

A finite organization is a Mathlib `Setoid`: tasks in the same equivalence class
use internal governance; tasks in distinct classes use external contracting.
Each ordered pair pays one supplied cost. The intended costs are nonnegative,
but the accounting identities also hold for signed costs. The model has no
fixed overhead, bargaining, price formation, cascade or equilibrium assumption.

The exact merger/split ledger keeps every changed pair. The pointwise minimum
is a global lower bound; the sum of disagreement penalties is an exact excess
over this bound and a regret certificate, even when the bound is not realizable
by an equivalence relation.

## References

* R. H. Coase (1937), *The Nature of the Firm*,
  [DOI: 10.1111/j.1468-0335.1937.tb00002.x](https://doi.org/10.1111/j.1468-0335.1937.tb00002.x).
* N. Bansal, A. Blum and S. Chawla (2004), *Correlation Clustering*,
  [DOI: 10.1023/B:MACH.0000033116.57574.95](https://doi.org/10.1023/B:MACH.0000033116.57574.95).

The additive disagreement model is classical. This module formalizes the
boundary-cost accounting and choice certificate, not a historical novelty claim.
-/

@[expose] public section

open scoped BigOperators
open Finset
open MathEconLib.Preferences

namespace MathEconLib.Choice.OrganizationBoundary

variable {I : Type*} [Fintype I]

/-- Cost of one directed relationship in a partition. -/
noncomputable def pairCost (g t : I × I → ℝ) (p : Setoid I) (e : I × I) : ℝ := by
  classical
  exact if p.r e.1 e.2 then g e else t e

/-- The total directed governance and transaction cost. -/
noncomputable def cost (g t : I × I → ℝ) (p : Setoid I) : ℝ :=
  ∑ e, pairCost g t p e

/-- A coarsening preserves every previously internal relationship. -/
def Coarsens (p q : Setoid I) : Prop :=
  ∀ i j, p.r i j → q.r i j

/-- Relationships which become internal when moving from p to q. -/
noncomputable def newlyInternal (p q : Setoid I) : Finset (I × I) := by
  classical
  exact univ.filter fun e => ¬ p.r e.1 e.2 ∧ q.r e.1 e.2

/-- Nonnegative stipulated pair costs give a nonnegative total cost. -/
theorem cost_nonneg {g t : I × I → ℝ} (hg : ∀ e, 0 ≤ g e) (ht : ∀ e, 0 ≤ t e)
    (p : Setoid I) : 0 ≤ cost g t p := by
  classical
  unfold cost
  apply sum_nonneg
  intro e _
  by_cases he : p.r e.1 e.2
  · simpa [pairCost, he] using hg e
  · simpa [pairCost, he] using ht e

/-- Exact savings from an arbitrary reorganization: newly internal pairs earn their
external-minus-internal savings; newly external pairs pay the reverse. -/
theorem cost_sub_eq (g t : I × I → ℝ) (p q : Setoid I) :
    cost g t p - cost g t q =
      (∑ e ∈ newlyInternal p q, (t e - g e)) -
        ∑ e ∈ newlyInternal q p, (t e - g e) := by
  classical
  simp only [cost, newlyInternal, sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  by_cases hp : p.r e.1 e.2 <;> by_cases hq : q.r e.1 e.2 <;>
    simp [pairCost, hp, hq] <;> ring

/-- In a coarsening, no previously internal pair becomes external. -/
theorem newlyInternal_reverse_eq_empty {p q : Setoid I} (h : Coarsens p q) :
    newlyInternal q p = ∅ := by
  classical
  ext e
  constructor
  · intro he
    have hpair := (Finset.mem_filter.mp he).2
    exact (hpair.1 (h _ _ hpair.2)).elim
  · intro he
    exact (by simpa using he : False).elim

/-- Exact weak merger criterion for any coarsening, including simultaneous mergers. -/
theorem merger_iff (g t : I × I → ℝ) {p q : Setoid I} (h : Coarsens p q) :
    cost g t q ≤ cost g t p ↔ 0 ≤ ∑ e ∈ newlyInternal p q, (t e - g e) := by
  rw [← sub_nonneg, cost_sub_eq, newlyInternal_reverse_eq_empty h, sum_empty, sub_zero]

/-- A refinement saves money precisely when the relationships it externalizes have
weakly nonpositive total external-minus-internal savings. -/
theorem split_iff (g t : I × I → ℝ) {p q : Setoid I} (h : Coarsens q p) :
    cost g t q ≤ cost g t p ↔ (∑ e ∈ newlyInternal q p, (t e - g e)) ≤ 0 := by
  rw [← sub_nonneg, cost_sub_eq, newlyInternal_reverse_eq_empty h, sum_empty, zero_sub,
    neg_nonneg]

/-- If every changed pair weakly favors integration, the coarsening cannot raise cost. -/
theorem cost_le_of_pairwise_merger (g t : I × I → ℝ) {p q : Setoid I}
    (h : Coarsens p q) (hc : ∀ e ∈ newlyInternal p q, g e ≤ t e) :
    cost g t q ≤ cost g t p :=
  (merger_iff g t h).2 (sum_nonneg fun e he => sub_nonneg.mpr (hc e he))

/-- The relaxed cost of separately choosing the cheaper governance mode for each pair. -/
noncomputable def pairwiseFloor (g t : I × I → ℝ) : ℝ :=
  ∑ e, min (g e) (t e)

/-- The pointwise disagreement penalty, always nonnegative. -/
noncomputable def disagreement (g t : I × I → ℝ) (p : Setoid I) (e : I × I) : ℝ := by
  classical
  exact if p.r e.1 e.2 then max (g e - t e) 0 else max (t e - g e) 0

/-- The pairwise relaxation is a lower bound, not necessarily an attainable cost. -/
theorem pairwiseFloor_le_cost (g t : I × I → ℝ) (p : Setoid I) :
    pairwiseFloor g t ≤ cost g t p := by
  classical
  unfold pairwiseFloor cost
  apply sum_le_sum
  intro e _
  by_cases he : p.r e.1 e.2
  · simpa [pairCost, he] using min_le_left (g e) (t e)
  · simpa [pairCost, he] using min_le_right (g e) (t e)

/-- The exact excess over the relaxation is the total pairwise disagreement penalty. -/
theorem cost_sub_floor_eq (g t : I × I → ℝ) (p : Setoid I) :
    cost g t p - pairwiseFloor g t = ∑ e, disagreement g t p e := by
  classical
  simp only [cost, pairwiseFloor, ← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  by_cases he : p.r e.1 e.2
  · by_cases h : g e ≤ t e
    · simp [pairCost, disagreement, he, min_eq_left h, max_eq_right (sub_nonpos.mpr h)]
    · simp [pairCost, disagreement, he, min_eq_right (le_of_lt (lt_of_not_ge h)),
        max_eq_left (sub_nonneg.mpr (le_of_lt (lt_of_not_ge h)))]
  · by_cases h : t e ≤ g e
    · simp [pairCost, disagreement, he, min_eq_right h, max_eq_right (sub_nonpos.mpr h)]
    · simp [pairCost, disagreement, he, min_eq_left (le_of_lt (lt_of_not_ge h)),
        max_eq_left (sub_nonneg.mpr (le_of_lt (lt_of_not_ge h)))]

/-- A partition which implements a cheaper mode for every pair achieves the lower bound. -/
theorem cost_eq_floor_of_pairwise (g t : I × I → ℝ) (p : Setoid I)
    (hi : ∀ e : I × I, p.r e.1 e.2 → g e ≤ t e)
    (he : ∀ e : I × I, ¬ p.r e.1 e.2 → t e ≤ g e) :
    cost g t p = pairwiseFloor g t := by
  classical
  unfold cost pairwiseFloor
  apply sum_congr rfl
  intro e _
  by_cases hp : p.r e.1 e.2
  · simp [pairCost, hp, min_eq_left (hi e hp)]
  · simp [pairCost, hp, min_eq_right (he e hp)]

/-- The exact pairwise disagreement is a regret upper bound against any alternative
partition, even if the pointwise relaxation is infeasible. -/
theorem regret_le_disagreement (g t : I × I → ℝ) (p q : Setoid I) :
    cost g t p - cost g t q ≤ ∑ e, disagreement g t p e := by
  rw [← cost_sub_floor_eq]
  exact sub_le_sub_left (pairwiseFloor_le_cost g t q) _

/-- A feasible partition attaining the relaxation is a maximizer of negative cost,
using the library's native choice correspondence. -/
theorem mem_maximizers_of_cost_eq_floor (g t : I × I → ℝ) {S : Set (Setoid I)}
    {p : Setoid I} (hp : p ∈ S) (hfloor : cost g t p = pairwiseFloor g t) :
    p ∈ Choice.maximizers (Preference.ofUtility (fun q => -cost g t q)) S := by
  rw [Choice.mem_maximizers_ofUtility]
  refine ⟨hp, ?_⟩
  intro q _
  change -cost g t q ≤ -cost g t p
  rw [hfloor]
  exact neg_le_neg (pairwiseFloor_le_cost g t q)

end MathEconLib.Choice.OrganizationBoundary
