/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ComparativeStatics.ThresholdCascade
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset

/-!
# Minimum recruitment cost for universal adoption

A sponsor pays once for each additional committed user. The recruitment price
is distinct from the private cost governing voluntary adoption. Existing
commitments are free. For a monotone response, every successful plan must
recruit from each nonempty resistant group missed by current commitments.
Any one of these groups gives an exact recursion for the remaining budget.

This is a finite enumeration approach to weighted target set selection.
See *Parameterized complexity of weighted target set selection* (2025),
https://doi.org/10.1016/j.tcs.2025.115414. We allow general monotone responses
and existing commitments and make no complexity claim.
-/

@[expose] public section

namespace MathEconLib.ComparativeStatics.ThresholdCascade

open Finset

variable {ι R : Type*} [DecidableEq ι] [Fintype ι]
  (willing : Finset ι → Finset ι) [AddCommMonoid R] [LinearOrder R] (price : ι → R)

/-- Successful paid additions to the baseline commitments. -/
def plans (base : Finset ι) : Finset (Finset ι) :=
  baseᶜ.powerset.filter fun s => outcome willing (base ∪ s) = univ

/-- Existing commitments cannot be billed a second time. -/
theorem mem_plans {base s : Finset ι} :
    s ∈ plans willing base ↔ Disjoint base s ∧ outcome willing (base ∪ s) = univ := by
  rw [plans, mem_filter, mem_powerset, subset_compl_iff_disjoint_left]

/-- Paying for every remaining user always suffices. -/
theorem plans_nonempty (base : Finset ι) : (plans willing base).Nonempty := by
  refine ⟨baseᶜ, (mem_plans willing).mpr ⟨disjoint_compl_right, ?_⟩⟩
  rw [union_compl]
  exact Subset.antisymm (subset_univ _) (seed_subset_users willing univ _)

/-- Least additional expenditure, computed by finite enumeration. -/
def minimumCost (base : Finset ι) : R :=
  ((plans willing base).image fun s => ∑ i ∈ s, price i).min'
    ((plans_nonempty willing base).image _)

/-- A successful plan realizes the exact minimum. -/
theorem minimumCost_attained (base : Finset ι) :
    ∃ s ∈ plans willing base, ∑ i ∈ s, price i = minimumCost willing price base :=
  mem_image.mp (min'_mem _ _)

/-- A single feasible plan gives an upper bound. -/
theorem minimumCost_le {base s : Finset ι} (hs : s ∈ plans willing base) :
    minimumCost willing price base ≤ ∑ i ∈ s, price i :=
  min'_le _ _ (mem_image_of_mem _ hs)

/-- Exact budget feasibility, including equality at the optimum. -/
theorem minimumCost_le_iff (base : Finset ι) (budget : R) :
    minimumCost willing price base ≤ budget ↔
      ∃ s, Disjoint base s ∧ outcome willing (base ∪ s) = univ ∧ ∑ i ∈ s, price i ≤ budget := by
  constructor
  · intro h
    obtain ⟨s, hs, he⟩ := minimumCost_attained willing price base
    obtain ⟨hd, hu⟩ := (mem_plans willing).mp hs
    exact ⟨s, hd, hu, he.trans_le h⟩
  · rintro ⟨s, hd, hu, hb⟩
    exact (minimumCost_le willing price ((mem_plans willing).mpr ⟨hd, hu⟩)).trans hb

/-- Static covering test for a proposed plan. Only groups missed by the baseline matter. -/
theorem mem_plans_iff_hits (hm : Monotone willing) (base s : Finset ι) :
    s ∈ plans willing base ↔ Disjoint base s ∧
      ∀ g : Finset ι, g.Nonempty → Resistant willing g → Disjoint base g → ¬ Disjoint s g := by
  simp only [mem_plans, outcome_eq_univ_iff willing hm, disjoint_union_left, not_and]

/-- The dynamic minimum is the attained minimum cost of a static hitting set. -/
theorem minimumCost_isLeast (hm : Monotone willing) (base : Finset ι) :
    IsLeast {c : R | ∃ s : Finset ι, Disjoint base s ∧
      (∀ g : Finset ι, g.Nonempty → Resistant willing g → Disjoint base g → ¬ Disjoint s g) ∧
      ∑ i ∈ s, price i = c} (minimumCost willing price base) := by
  constructor
  · obtain ⟨s, hs, he⟩ := minimumCost_attained willing price base
    obtain ⟨hd, hh⟩ := (mem_plans_iff_hits willing hm base s).mp hs
    exact ⟨s, hd, hh, he⟩
  · rintro _ ⟨s, hd, hh, rfl⟩
    exact minimumCost_le willing price ((mem_plans_iff_hits willing hm base s).mpr ⟨hd, hh⟩)

variable [AddLeftMono R]

/-- Once adoption is universal, no further spending is needed at nonnegative prices. -/
theorem minimumCost_eq_zero (hp : ∀ i, 0 ≤ price i) {base : Finset ι}
    (hu : outcome willing base = univ) : minimumCost willing price base = 0 := by
  obtain ⟨s, _, he⟩ := minimumCost_attained willing price base
  refine le_antisymm ?_ (he ▸ sum_nonneg fun i _ => hp i)
  have h : ∅ ∈ plans willing base := by simp [mem_plans, hu]
  simpa using minimumCost_le willing price h

omit [AddLeftMono R] in
/-- Committing to a particular new recruit and optimizing the remainder gives an upper bound. -/
theorem minimumCost_le_recruit {base : Finset ι} {i : ι} (hi : i ∉ base) :
    minimumCost willing price base ≤ price i + minimumCost willing price (insert i base) := by
  obtain ⟨s, hs, he⟩ := minimumCost_attained willing price (insert i base)
  obtain ⟨hd, hu⟩ := (mem_plans willing).mp hs
  obtain ⟨his, hds⟩ := disjoint_insert_left.mp hd
  rw [← he, ← sum_insert his]
  apply minimumCost_le willing price
  rw [mem_plans, disjoint_insert_right, union_insert, ← insert_union]
  exact ⟨⟨hi, hds⟩, hu⟩

/-- Bellman equation. Choose any missed resistant group and branch only over its members.
Each branch strictly enlarges the baseline. The identity does not require positive prices. -/
theorem minimumCost_eq_min_recruit (hm : Monotone willing) {base g : Finset ι}
    (hg : g.Nonempty) (hr : Resistant willing g) (hd : Disjoint base g) :
    minimumCost willing price base =
      (g.image fun i => price i + minimumCost willing price (insert i base)).min'
        (hg.image _) := by
  apply le_antisymm
  · apply le_min'
    intro c hc
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hc
    exact minimumCost_le_recruit willing price (disjoint_left.mp hd.symm hi)
  · obtain ⟨s, hs, he⟩ := minimumCost_attained willing price base
    obtain ⟨hds, hits⟩ := (mem_plans_iff_hits willing hm base s).mp hs
    obtain ⟨i, hi, hig⟩ := not_disjoint_iff.mp (hits g hg hr hd)
    have rest : s.erase i ∈ plans willing (insert i base) := by
      rw [mem_plans, disjoint_insert_left, insert_union, ← union_insert, insert_erase hi]
      exact ⟨⟨notMem_erase _ _, hds.mono_right (erase_subset _ _)⟩, ((mem_plans willing).mp hs).2⟩
    refine (min'_le _ _ (mem_image_of_mem _ hig)).trans ?_
    exact (add_le_add_right (minimumCost_le willing price rest) (price i)).trans_eq
      (by rw [← sum_insert (notMem_erase i s), insert_erase hi, he])

/-- A failed rollout supplies a group for the recursion without a separate search. -/
theorem minimumCost_of_failure (hm : Monotone willing) {base : Finset ι}
    (hu : outcome willing base ≠ univ) :
    ∃ h : (outcome willing base)ᶜ.Nonempty, minimumCost willing price base =
      ((outcome willing base)ᶜ.image fun i =>
        price i + minimumCost willing price (insert i base)).min' (h.image _) := by
  obtain ⟨hd, hr⟩ := (greatest_holdouts willing hm base).1
  obtain ⟨i, hi⟩ := not_forall.mp (mt eq_univ_iff_forall.mpr hu)
  have h : (outcome willing base)ᶜ.Nonempty := ⟨i, mem_compl.mpr hi⟩
  exact ⟨h, minimumCost_eq_min_recruit willing price hm h hr hd⟩

omit [AddLeftMono R] in
/-- A network budget test using only directed benefits, private costs and recruitment prices.
The sponsor and the merchants may measure costs in different units. -/
theorem minimumCost_threshold_le_iff {V : Type*} [AddCommMonoid V] [LinearOrder V]
    [AddLeftMono V] (benefit : ι → ι → V) (cost : ι → V) (hb : ∀ i j, 0 ≤ benefit i j)
    (base : Finset ι) (budget : R) :
    minimumCost (threshold benefit cost) price base ≤ budget ↔
      ∃ s, Disjoint base s ∧
        (∀ g : Finset ι, g.Nonempty → Disjoint (base ∪ s) g →
          ∃ i ∈ g, cost i ≤ ∑ j ∈ gᶜ, benefit i j) ∧ ∑ i ∈ s, price i ≤ budget := by
  simp only [minimumCost_le_iff, full_adoption_iff benefit cost hb]

end MathEconLib.ComparativeStatics.ThresholdCascade
