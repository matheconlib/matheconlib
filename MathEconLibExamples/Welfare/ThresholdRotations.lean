/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
-/
module

public import MathEconLib.Welfare
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Pareto improvements between two insertions of goods

Fix the bundles for one round of the allocation algorithm. An ownership permutation sends
each agent to a bundle label. An agent points to another owner if her own utility falls
strictly below her threshold for that owner's bundle. Rotating a directed cycle gives each
participant the bundle of her successor.

`reassignments_le` bounds any sequence of nontrivial reassignments in which every mover
strictly gains. Each agent can change bundles at most `n - 1` times, and at least two agents
move in each step. This gives at most `n * (n - 1) / 2` steps for any preorder of utilities.
`paretoImprovement_and_rotation_bound_half` specializes this argument to threshold cycles
and proves Pareto improvement. The original bound in Lemma 3 follows as a corollary.

The paper uses a common ranking and `14/15 ≤ β ≤ 1`. Only nonnegative values and the upper
bound on `β` enter this part. The argument does not inspect disjointness or coverage of the
fixed bundles. It does not prove initialization, the insertion invariants, the PMMS or EFX
guarantees, or a running time for the full algorithm.

## References

Yuanhongde Wang (2026), *A Polynomial-Time 5/6-EPMMS Algorithm and Improved Simultaneous
PMMS–EFX Guarantees*, Lemma 3, [preprint](https://doi.org/10.5281/zenodo.24930288).
The original argument appears as `rotated_values`, `fewer_debts` and `rotation_bound`
in `lean/EndToEnd.lean` ([source](https://github.com/zianyan233/epmms-fair-allocation),
revision `74394b75387477a6dbdc4eb9727b6634d75142ad`).
The sharper counting proof was suggested by Tetsuya Kaji in review of this example.
Ordinary envy-cycle elimination predates this threshold rule; see Lipton, Markakis,
Mossel and Saberi (2004), *On Approximately Fair Allocations of Indivisible Goods*.
-/

namespace MathEconLib.Welfare.Examples.ThresholdRotations

open Preferences Finset

variable {I : Type*} [Fintype I]

/-- An agent who strictly gains with every move never returns to a bundle, so moves at most
`card B - 1` times. The potential is the number of bundles better than the current one. -/
private theorem moves_le {B α : Type*} [Fintype B] [DecidableEq B] [Preorder α] (u : B → α)
    (own : ℕ → B) (t : ℕ) (step : ∀ k < t, own (k + 1) ≠ own k → u (own k) < u (own (k + 1))) :
    #{k ∈ range t | own (k + 1) ≠ own k} ≤ Fintype.card B - 1 := by
  classical
  let better := fun b ↦ (univ.filter fun c ↦ u b < u c)
  have budget : ∀ n ≤ t, #{k ∈ range n | own (k + 1) ≠ own k} + #(better (own n)) ≤
      #(better (own 0)) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have ih := ih (Nat.le_of_succ_le hn)
      rw [range_add_one, filter_insert]
      split_ifs with hm
      · have gain := step n hn hm
        have drop : #(better (own (n + 1))) < #(better (own n)) := by
          refine card_lt_card ((ssubset_iff_of_subset fun c hc ↦ ?_).2 ⟨own (n + 1), ?_, ?_⟩)
          · exact mem_filter.2 ⟨mem_univ _, gain.trans (mem_filter.1 hc).2⟩
          · exact mem_filter.2 ⟨mem_univ _, gain⟩
          · exact fun h ↦ lt_irrefl _ (mem_filter.1 h).2
        rw [card_insert_of_notMem (by simp)]
        omega
      · rwa [not_not.mp hm]
  have start : #(better (own 0)) ≤ Fintype.card B - 1 := by
    rw [← card_univ, ← card_erase_of_mem (mem_univ (own 0))]
    exact card_le_card fun c hc ↦
      mem_erase.2 ⟨fun h ↦ lt_irrefl _ (h ▸ (mem_filter.1 hc).2), mem_univ _⟩
  have := budget t le_rfl
  omega

/-- If every agent who moves strictly gains, at most `n * (n - 1) / 2` nontrivial reassignments
of `n` fixed bundles are possible: each agent moves at most `n - 1` times, and each reassignment
moves at least two agents. -/
public theorem reassignments_le {α : Type*} [Preorder α] (u : I → I → α)
    (π : ℕ → Equiv.Perm I) (t : ℕ) (ne : ∀ k < t, π (k + 1) ≠ π k)
    (step : ∀ k < t, ∀ i, π (k + 1) i ≠ π k i → u i (π k i) < u i (π (k + 1) i)) :
    t ≤ Fintype.card I * (Fintype.card I - 1) / 2 := by
  classical
  have two : ∀ k ∈ range t, 2 ≤ #{i | π (k + 1) i ≠ π k i} := by
    intro k hk
    have hσ : (π (k + 1)).trans (π k).symm ≠ 1 := fun h ↦ ne k (mem_range.1 hk) <|
      Equiv.ext fun i ↦ by simpa using congrArg (π k) (Equiv.congr_fun h i)
    refine (Equiv.Perm.two_le_card_support_of_ne_one hσ).trans (card_le_card fun i hi ↦ ?_)
    exact mem_filter.2 ⟨mem_univ _, fun h ↦ Equiv.Perm.mem_support.1 hi (by simp [h])⟩
  have total : ∑ k ∈ range t, #{i | π (k + 1) i ≠ π k i} ≤
      Fintype.card I * (Fintype.card I - 1) :=
    calc ∑ k ∈ range t, #{i | π (k + 1) i ≠ π k i}
        = ∑ i : I, #{k ∈ range t | π (k + 1) i ≠ π k i} := by
          simp only [card_filter]; exact sum_comm
      _ ≤ ∑ _i : I, (Fintype.card I - 1) :=
          sum_le_sum fun i _ ↦ moves_le (u i) (fun k ↦ π k i) t fun k hk ↦ step k hk i
      _ = _ := by simp
  have := sum_le_sum two
  simp only [sum_const, card_range, smul_eq_mul] at this
  omega

/-- In a run of `t` threshold cycles on fixed bundles `B`, each reassignment improves
welfare in the Pareto sense and the number of rotations is bounded independently of the
number of goods. Only the prefix through time `t` of the ownership path `π` matters. -/
public theorem paretoImprovement_and_rotation_bound_half {G : Type*}
    (v : I → G → ℝ) (hv : ∀ i g, 0 ≤ v i g)
    (B : I → Finset G) {β : ℝ} (hβ : β ≤ 1) (π : ℕ → Equiv.Perm I) (t : ℕ) :
    let u := fun i b ↦ ∑ g ∈ B b, v i g
    let least := fun i b ↦ if h : (B b).Nonempty then (B b).inf' h (v i) else 0
    let T := fun i b ↦ max (β * u i b) (min (u i b) (5 / 7 * (u i b + least i b)))
    (∀ k < t, ∃ σ : Equiv.Perm I, σ.IsCycle ∧ π (k + 1) = σ.trans (π k) ∧
      ∀ i, σ i ≠ i → u i (π k i) < T i (π k (σ i))) →
    (∀ k < t, ParetoImprovement
      (fun i ↦ Preference.ofUtility (fun ρ : Equiv.Perm I ↦ u i (ρ i))) (π k) (π (k + 1))) ∧
    t ≤ Fintype.card I * (Fintype.card I - 1) / 2 := by
  classical
  intro u least T run
  have cap (i b : I) : T i b ≤ u i b :=
    max_le (mul_le_of_le_one_left (sum_nonneg fun g _ ↦ hv i g) hβ) (min_le_left _ _)
  have gain (k : ℕ) (hk : k < t) (i : I) (hi : π (k + 1) i ≠ π k i) :
      u i (π k i) < u i (π (k + 1) i) := by
    obtain ⟨σ, _, next, edge⟩ := run k hk
    rw [next] at hi ⊢
    exact (edge i fun h ↦ hi (by simp [h])).trans_le (cap _ _)
  have ne (k : ℕ) (hk : k < t) : π (k + 1) ≠ π k := by
    obtain ⟨σ, cycle, next, _⟩ := run k hk
    exact fun h ↦ cycle.ne_one <| Equiv.ext fun i ↦ by
      simpa using Equiv.congr_fun (next.symm.trans h) i
  refine ⟨fun k hk ↦ ?_, reassignments_le u π t ne gain⟩
  obtain ⟨j, hj⟩ := not_forall.1 fun h ↦ ne k hk (Equiv.ext h)
  refine (paretoImprovement_iff_lt (fun _ ↦ Preference.isRepresentedBy_ofUtility _)).2
    (Pi.lt_def.mpr ⟨fun i ↦ ?_, j, gain k hk j hj⟩)
  by_cases hi : π (k + 1) i = π k i
  · exact (congrArg (u i) hi).ge
  · exact (gain k hk i hi).le

/-- Recover the original rotation estimate from the stronger two-movers bound. -/
public theorem paretoImprovement_and_rotation_bound {G : Type*}
    (v : I → G → ℝ) (hv : ∀ i g, 0 ≤ v i g)
    (B : I → Finset G) {β : ℝ} (hβ : β ≤ 1) (π : ℕ → Equiv.Perm I) (t : ℕ) :
    let u := fun i b ↦ ∑ g ∈ B b, v i g
    let least := fun i b ↦ if h : (B b).Nonempty then (B b).inf' h (v i) else 0
    let T := fun i b ↦ max (β * u i b) (min (u i b) (5 / 7 * (u i b + least i b)))
    (∀ k < t, ∃ σ : Equiv.Perm I, σ.IsCycle ∧ π (k + 1) = σ.trans (π k) ∧
      ∀ i, σ i ≠ i → u i (π k i) < T i (π k (σ i))) →
    (∀ k < t, ParetoImprovement
      (fun i ↦ Preference.ofUtility (fun ρ : Equiv.Perm I ↦ u i (ρ i))) (π k) (π (k + 1))) ∧
    t ≤ Fintype.card I * (Fintype.card I - 1) := by
  intro u least T run
  obtain ⟨h, ht⟩ := paretoImprovement_and_rotation_bound_half v hv B hβ π t run
  exact ⟨h, ht.trans (Nat.div_le_self _ _)⟩

end MathEconLib.Welfare.Examples.ThresholdRotations
