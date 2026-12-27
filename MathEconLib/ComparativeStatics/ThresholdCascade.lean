/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Fintype.Card

/-!
# Irreversible adoption in a finite market

A merchant joins a payment standard when the benefit from participating trading
partners covers its cost. With nonnegative benefits, a failed rollout has a
certificate: a group of nonusers who would still decline if every outsider joined.
Seeding every such nonempty group is necessary and sufficient for full coverage.

Here benefits can be directed and costs heterogeneous. The general least-outcome and holdout
results require monotone willingness to join.

## Main statements

* `stable`: the number of initially uncommitted merchants bounds stabilization time.
* `outcome_least`: the terminal outcome is the least closed superset of the seed.
* `terminal_eq_outcome`: schedules that reach a standstill agree under monotone willingness.
* `greatest_holdouts`: the complement of the outcome is the greatest resistant group disjoint
  from the seed.
* `full_adoption_iff`: the boundary-benefit criterion for full adoption.

## References

* Easley and Kleinberg (2010), *Networks, Crowds, and Markets*, §19.3 (Cascades and
  Clusters). <https://www.cs.cornell.edu/home/kleinber/networks-book/networks-book-ch19.pdf>
-/

@[expose] public section

namespace MathEconLib.ComparativeStatics.ThresholdCascade

open Finset

variable {ι : Type*} [DecidableEq ι] (willing : Finset ι → Finset ι)

/-- Simultaneous adoption for a specified number of rounds, starting from committed users. -/
def users (seed : Finset ι) : ℕ → Finset ι
  | 0 => seed
  | n + 1 => users seed n ∪ willing (users seed n)

/-- Commitments persist. -/
theorem seed_subset_users (seed : Finset ι) (n : ℕ) : seed ⊆ users willing seed n := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih => exact ih.trans subset_union_left

/-- Under monotone willingness, a market closed to new entrants bounds every rollout starting
inside it. -/
theorem users_subset (hm : Monotone willing) {seed t : Finset ι}
    (hs : seed ⊆ t) (ht : willing t ⊆ t) (n : ℕ) : users willing seed n ⊆ t := by
  induction n with
  | zero => exact hs
  | succ n ih => exact union_subset ih (Subset.trans (hm ih) ht)

variable [Fintype ι]

/-- The number of initially uncommitted merchants bounds the time to stabilization. -/
theorem stable (seed : Finset ι) (n : ℕ) (hn : Fintype.card ι ≤ seed.card + n) :
    willing (users willing seed n) ⊆ users willing seed n := by
  have growth (k : ℕ) (h : ¬ willing (users willing seed k) ⊆ users willing seed k) :
      seed.card + k < (users willing seed (k + 1)).card := by
    induction k with
    | zero =>
      apply card_lt_card
      exact ⟨subset_union_left, fun he => h (Subset.trans subset_union_right he)⟩
    | succ k ih =>
      have prev : ¬ willing (users willing seed k) ⊆ users willing seed k := by
        intro hp
        apply h
        rw [users, union_eq_left.mpr hp]
        exact hp
      have strict : users willing seed (k + 1) ⊂ users willing seed (k + 2) :=
        ⟨subset_union_left, fun he => h (Subset.trans subset_union_right he)⟩
      exact lt_of_le_of_lt (Nat.succ_le_of_lt (ih prev)) (card_lt_card strict)
  by_contra h
  exact (Nat.not_lt_of_ge ((card_le_univ _).trans hn)) (growth n h)

/-- Final users after all possible rounds of adoption. -/
def outcome (seed : Finset ι) : Finset ι :=
  users willing seed (Fintype.card ι - seed.card)

/-- Under monotone willingness, the rollout reaches the least closed superset of the seed. -/
theorem outcome_least (hm : Monotone willing) (seed : Finset ι) :
    IsLeast {t : Finset ι | seed ⊆ t ∧ willing t ⊆ t} (outcome willing seed) :=
  ⟨⟨seed_subset_users willing seed _, stable willing seed _ (by omega)⟩,
    fun _ ht => users_subset willing hm ht.1 ht.2 _⟩

/-- Under monotone willingness, more initial users cannot reduce eventual participation. -/
theorem outcome_mono (hm : Monotone willing) : Monotone (outcome willing) := by
  intro s t h
  obtain ⟨ht, hc⟩ := (outcome_least willing hm t).1
  exact (outcome_least willing hm s).2 ⟨Subset.trans h ht, hc⟩

/-- Under monotone willingness, any schedule adding only willing users, possibly one at a time,
has the same terminal market if it runs until no further adoption is possible. -/
theorem terminal_eq_outcome (hm : Monotone willing) (path : ℕ → Finset ι) (n : ℕ)
    (hstep : ∀ k < n, path k ⊆ path (k + 1) ∧
      path (k + 1) ⊆ path k ∪ willing (path k))
    (hstop : willing (path n) ⊆ path n) : path n = outcome willing (path 0) := by
  have least := outcome_least willing hm (path 0)
  have bounds (k : ℕ) (hk : k ≤ n) :
      path 0 ⊆ path k ∧ path k ⊆ outcome willing (path 0) := by
    induction k with
    | zero => exact ⟨Subset.rfl, least.1.1⟩
    | succ k ih =>
      obtain ⟨hl, hu⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨ha, hb⟩ := hstep k hk
      exact ⟨hl.trans ha, hb.trans (union_subset hu (Subset.trans (hm hu) least.1.2))⟩
  obtain ⟨hl, hu⟩ := bounds n le_rfl
  exact Subset.antisymm hu (least.2 ⟨hl, hstop⟩)

/-- Every member declines even with universal adoption outside the group. -/
def Resistant (group : Finset ι) : Prop := willing groupᶜ ⊆ groupᶜ

/-- Under monotone willingness, the final holdouts are the greatest resistant group disjoint from
the seed. -/
theorem greatest_holdouts (hm : Monotone willing) (seed : Finset ι) :
    IsGreatest {g : Finset ι | Disjoint seed g ∧ Resistant willing g}
      (outcome willing seed)ᶜ := by
  have least := outcome_least willing hm seed
  constructor
  · rw [Set.mem_ofPred_eq, ← subset_compl_iff_disjoint_right, Resistant, compl_compl]
    exact least.1
  · intro g hg
    exact Finset.subset_compl_comm.mpr
      (least.2 ⟨subset_compl_iff_disjoint_right.mpr hg.1, hg.2⟩)

/-- Under monotone willingness, a certificate of failure for one specified merchant. -/
theorem notMem_outcome_iff (hm : Monotone willing) (seed : Finset ι) (i : ι) :
    i ∉ outcome willing seed ↔
      ∃ g, i ∈ g ∧ Disjoint seed g ∧ Resistant willing g := by
  have best := greatest_holdouts willing hm seed
  exact ⟨fun hi => ⟨_, mem_compl.mpr hi, best.1⟩,
    fun ⟨_, hi, hg⟩ => mem_compl.mp (best.2 hg hi)⟩

/-- Under monotone willingness, full coverage holds exactly when seeds hit every nonempty
resistant group. -/
theorem outcome_eq_univ_iff (hm : Monotone willing) (seed : Finset ι) :
    outcome willing seed = univ ↔
      ∀ g : Finset ι, g.Nonempty → Resistant willing g → ¬ Disjoint seed g := by
  rw [eq_univ_iff_forall]
  constructor
  · rintro h g ⟨i, hi⟩ hr hd
    exact (notMem_outcome_iff willing hm seed i).mpr ⟨g, hi, hd, hr⟩ (h i)
  · intro h i
    by_contra hi
    obtain ⟨g, hg, hd, hr⟩ := (notMem_outcome_iff willing hm seed i).mp hi
    exact h g ⟨i, hg⟩ hr hd

section Weighted

variable {R : Type*} [AddCommMonoid R] [LinearOrder R] [AddLeftMono R]
  (benefit : ι → ι → R) (cost : ι → R)

/-- Merchant `i` counts the benefit from each participating partner `j`. Ties favor adoption. -/
def threshold (s : Finset ι) : Finset ι :=
  univ.filter fun i => cost i ≤ ∑ j ∈ s, benefit i j

omit [DecidableEq ι] in
/-- Nonnegative trading benefits make participation complementary. -/
theorem threshold_mono (hb : ∀ i j, 0 ≤ benefit i j) :
    Monotone (threshold benefit cost) := by
  intro s t h i hi
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.trans
    (sum_le_sum_of_subset_of_nonneg h fun j _ _ => hb i j)⟩

omit [AddLeftMono R] in
/-- Audit a proposed obstruction using just the benefits crossing its boundary. -/
theorem resistant_threshold_iff (g : Finset ι) :
    Resistant (threshold benefit cost) g ↔
      ∀ i ∈ g, (∑ j ∈ gᶜ, benefit i j) < cost i := by
  constructor
  · intro h i hi
    exact lt_of_not_ge fun he => mem_compl.mp (h (mem_filter.mpr ⟨mem_univ i, he⟩)) hi
  · intro h i hi
    exact mem_compl.mpr fun hg => (not_le.mpr (h i hg)) (mem_filter.mp hi).2

/-- With nonnegative trading benefits, every unseeded group must have a possible first entrant.
This test uses just the directed weights and costs, with no simulated path in the right-hand side. -/
theorem full_adoption_iff (hb : ∀ i j, 0 ≤ benefit i j) (seed : Finset ι) :
    outcome (threshold benefit cost) seed = univ ↔
      ∀ g : Finset ι, g.Nonempty → Disjoint seed g →
        ∃ i ∈ g, cost i ≤ ∑ j ∈ gᶜ, benefit i j := by
  rw [outcome_eq_univ_iff _ (threshold_mono benefit cost hb)]
  constructor
  · intro h g hg hd
    by_contra hn
    exact h g hg ((resistant_threshold_iff benefit cost g).mpr
      fun i hi => lt_of_not_ge fun he => hn ⟨i, hi, he⟩) hd
  · intro h g hg hr hd
    obtain ⟨i, hi, he⟩ := h g hg hd
    exact (not_le.mpr ((resistant_threshold_iff benefit cost g).mp hr i hi)) he

end Weighted

end MathEconLib.ComparativeStatics.ThresholdCascade
