/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ComparativeStatics.IndustrialResilience

/-!
# Industrial protection before the shock is known

One shield must work for every shock in a finite family. Failure regions may
vary with the shock. The minimum is the cheapest union of their boundaries,
charging once per firm. The executable search enumerates shields directly.
The single-shock dynamics and perfect protection assumptions are those of
`IndustrialResilience`.
-/

@[expose] public section

namespace MathEconLib.ComparativeStatics.IndustrialResilience

open Finset

variable {ι : Type*} [DecidableEq ι] (exposed : Finset ι → Finset ι)
  (shocks : Finset (Finset ι)) (essential : Finset ι)

/-- Pool the required protections across scenarios, paying once for shared firms. -/
def jointBoundary (regions : Finset ι → Finset ι) : Finset ι :=
  shocks.biUnion fun a => boundary exposed a (regions a)

variable [Fintype ι]

/-- Every shield covers the boundaries of its own realized losses. -/
theorem jointBoundary_subset (hm : Monotone exposed) (s : Finset ι) :
    jointBoundary exposed shocks (fun a => failures exposed a s) ⊆ s :=
  biUnion_subset_iff_forall_subset.mpr fun a _ => (failures_least exposed a hm s).1

/-- A single pruning step preserves the exact losses in every listed scenario. -/
theorem prune_all (hm : Monotone exposed) (s : Finset ι) {a : Finset ι} (ha : a ∈ shocks) :
    failures exposed a (jointBoundary exposed shocks (fun b => failures exposed b s)) =
      failures exposed a s :=
  Subset.antisymm ((failures_least exposed a hm _).2
    (subset_biUnion_of_mem (fun b => boundary exposed b (failures exposed b s)) ha))
    (failures_anti exposed a hm (jointBoundary_subset exposed shocks hm s))

/-- Static certificate with one allowable failure region per shock. -/
theorem robust_iff (hm : Monotone exposed) (s : Finset ι) :
    (∀ a ∈ shocks, Disjoint essential (failures exposed a s)) ↔
      ∃ regions, (∀ a ∈ shocks, Disjoint essential (regions a)) ∧
        jointBoundary exposed shocks regions ⊆ s := by
  constructor
  · exact fun h => ⟨fun a => failures exposed a s, h, jointBoundary_subset exposed shocks hm s⟩
  · rintro ⟨regions, hd, hb⟩ a ha
    exact (safe_iff exposed a hm essential s).mpr
      ⟨regions a, hd a ha, biUnion_subset_iff_forall_subset.mp hb a ha⟩

/-- Common shields that preserve the essential firms in every scenario. -/
def robustPlans : Finset (Finset ι) :=
  univ.powerset.filter fun s => ∀ a ∈ shocks, Disjoint essential (failures exposed a s)

/-- Membership requires a single plan chosen before observing the shock. -/
theorem mem_robustPlans (s : Finset ι) :
    s ∈ robustPlans exposed shocks essential ↔
      ∀ a ∈ shocks, Disjoint essential (failures exposed a s) := by
  simp [robustPlans]

/-- Complete protection is always feasible. -/
theorem robustPlans_nonempty :
    (robustPlans exposed shocks essential).Nonempty := by
  refine ⟨univ, (mem_robustPlans exposed shocks essential _).mpr ?_⟩
  intro a _
  have h (d : Finset ι) : d \ univ ⊆ (∅ : Finset ι) :=
    fun i hi => False.elim ((mem_sdiff.mp hi).2 (mem_univ i))
  exact Disjoint.mono_right (ThresholdCascade.users_subset
    (fun d => exposed d \ univ) (fun _ _ _ => (h _).trans (empty_subset _))
    (h a) (h _) _) (disjoint_empty_right _)

variable {R : Type*} [AddCommMonoid R] [LinearOrder R] (price : ι → R)

/-- Minimum expenditure on a common shield. -/
def robustCost : R :=
  ((robustPlans exposed shocks essential).image fun s => ∑ i ∈ s, price i).min'
    ((robustPlans_nonempty exposed shocks essential).image _)

/-- A common shield attains the minimum. -/
theorem robustCost_attained :
    ∃ s, (∀ a ∈ shocks, Disjoint essential (failures exposed a s)) ∧
      ∑ i ∈ s, price i = robustCost exposed shocks essential price := by
  obtain ⟨s, hs, he⟩ := mem_image.mp (min'_mem _
    ((robustPlans_nonempty exposed shocks essential).image (fun s => ∑ i ∈ s, price i)))
  exact ⟨s, (mem_robustPlans exposed shocks essential s).mp hs, he⟩

/-- Any feasible shield gives an upper bound. -/
theorem robustCost_le {s : Finset ι}
    (hs : ∀ a ∈ shocks, Disjoint essential (failures exposed a s)) :
    robustCost exposed shocks essential price ≤ ∑ i ∈ s, price i :=
  min'_le _ _ (mem_image_of_mem _ ((mem_robustPlans exposed shocks essential s).mpr hs))

/-- Exact ex ante budget test. -/
theorem robustCost_le_iff (budget : R) :
    robustCost exposed shocks essential price ≤ budget ↔
      ∃ s, (∀ a ∈ shocks, Disjoint essential (failures exposed a s)) ∧
        ∑ i ∈ s, price i ≤ budget := by
  constructor
  · intro h
    obtain ⟨s, hs, he⟩ := robustCost_attained exposed shocks essential price
    exact ⟨s, hs, he.trans_le h⟩
  · rintro ⟨s, hs, hc⟩
    exact (robustCost_le exposed shocks essential price hs).trans hc

/-- All optimal common shields, including ties and zero-price extras. -/
def optimalShields : Finset (Finset ι) :=
  (robustPlans exposed shocks essential).filter fun s =>
    ∑ i ∈ s, price i = robustCost exposed shocks essential price

/-- A plan is returned exactly when safe and no more expensive than any safe alternative. -/
theorem mem_optimalShields_iff (s : Finset ι) :
    s ∈ optimalShields exposed shocks essential price ↔
      (∀ a ∈ shocks, Disjoint essential (failures exposed a s)) ∧
      ∀ t, (∀ a ∈ shocks, Disjoint essential (failures exposed a t)) →
        ∑ i ∈ s, price i ≤ ∑ i ∈ t, price i := by
  rw [optimalShields, mem_filter, mem_robustPlans]
  refine and_congr_right fun hs => ⟨fun he t ht =>
    he.trans_le (robustCost_le exposed shocks essential price ht), fun h => ?_⟩
  obtain ⟨t, ht, he⟩ := robustCost_attained exposed shocks essential price
  exact le_antisymm ((h t ht).trans_eq he) (robustCost_le exposed shocks essential price hs)

/-- If every shock under consideration is contained in some stress scenario,
the stress budget suffices. Thus dominated shocks can be discarded. -/
theorem robustCost_le_of_dominated (hm : Monotone exposed)
    (stress : Finset (Finset ι)) (h : ∀ a ∈ shocks, ∃ b ∈ stress, a ⊆ b) :
    robustCost exposed shocks essential price ≤ robustCost exposed stress essential price := by
  obtain ⟨s, hs, he⟩ := robustCost_attained exposed stress essential price
  refine le_trans (robustCost_le exposed shocks essential price (s := s) ?_) he.le
  intro a ha
  obtain ⟨b, hb, hab⟩ := h a ha
  apply (hs b hb).mono_right
  apply (failures_least exposed a hm s).2
  have hsub : boundary exposed a (failures exposed b s) ⊆
      boundary exposed b (failures exposed b s) :=
    sdiff_subset_sdiff (union_subset_union hab Subset.rfl) Subset.rfl
  exact hsub.trans (failures_least exposed b hm s).1

variable [AddLeftMono R]

/-- Exact structural formula. The least joint boundary cost is attained by taking
the scenario losses of an optimal common shield as the regions. -/
theorem robustCost_isLeast (hm : Monotone exposed) (hp : ∀ i, 0 ≤ price i) :
    IsLeast {c : R | ∃ regions, (∀ a ∈ shocks, Disjoint essential (regions a)) ∧
      ∑ i ∈ jointBoundary exposed shocks regions, price i = c}
      (robustCost exposed shocks essential price) := by
  have bound (regions : Finset ι → Finset ι)
      (hd : ∀ a ∈ shocks, Disjoint essential (regions a)) :
      robustCost exposed shocks essential price ≤
        ∑ i ∈ jointBoundary exposed shocks regions, price i :=
    robustCost_le exposed shocks essential price
      ((robust_iff exposed shocks essential hm _).mpr ⟨regions, hd, Subset.rfl⟩)
  constructor
  · obtain ⟨s, hs, he⟩ := robustCost_attained exposed shocks essential price
    refine ⟨fun a => failures exposed a s, hs, le_antisymm ?_ (bound _ hs)⟩
    exact (sum_le_sum_of_subset_of_nonneg (jointBoundary_subset exposed shocks hm s)
      fun i _ _ => hp i).trans_eq he
  · rintro _ ⟨regions, hd, rfl⟩
    exact bound regions hd

/-- The budget required for each known shock is a lower bound on the common budget. -/
theorem minimumProtection_le_robustCost (hm : Monotone exposed) (hp : ∀ i, 0 ≤ price i)
    {a : Finset ι} (ha : a ∈ shocks) :
    minimumProtection exposed a essential price ≤ robustCost exposed shocks essential price := by
  obtain ⟨s, hs, he⟩ := robustCost_attained exposed shocks essential price
  exact (lower_bound exposed a essential price hm hp (hs a ha)).trans_eq he

/-- The optimum for a given shock suffices exactly when one of its cheapest
plans covers all scenarios. This applies in particular to a worst shock.
No uniqueness of that plan is assumed. -/
theorem robustCost_eq_single_iff (hm : Monotone exposed) (hp : ∀ i, 0 ≤ price i)
    {a : Finset ι} (ha : a ∈ shocks) :
    robustCost exposed shocks essential price = minimumProtection exposed a essential price ↔
      ∃ s, (∀ b ∈ shocks, Disjoint essential (failures exposed b s)) ∧
        ∑ i ∈ s, price i = minimumProtection exposed a essential price := by
  constructor
  · intro h
    obtain ⟨s, hs, he⟩ := robustCost_attained exposed shocks essential price
    exact ⟨s, hs, he.trans h⟩
  · rintro ⟨s, hs, he⟩
    exact le_antisymm ((robustCost_le exposed shocks essential price hs).trans_eq he)
      (minimumProtection_le_robustCost exposed shocks essential price hm hp ha)

/-- Suppose each revised shock adds to some original shock only losses
that can be covered by a common extra shield. Under monotone propagation and
nonnegative prices, its cost is paid at most once across all scenarios. -/
theorem robustCost_le_add_cover (revised : Finset (Finset ι)) (extra : Finset ι)
    (hm : Monotone exposed) (hp : ∀ i, 0 ≤ price i)
    (hc : ∀ b ∈ revised, ∃ a ∈ shocks, b \ a ⊆ extra) :
    robustCost exposed revised essential price ≤
      robustCost exposed shocks essential price + ∑ i ∈ extra, price i := by
  obtain ⟨s, hs, he⟩ := robustCost_attained exposed shocks essential price
  refine (robustCost_le exposed revised essential price (s := s ∪ extra) ?_).trans ?_
  · intro b hb
    obtain ⟨a, ha, hba⟩ := hc b hb
    exact safe_union_of_sdiff_subset exposed a essential hm (hs a ha) hba
  · rw [← he, ← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun i _ => hp i)

end MathEconLib.ComparativeStatics.IndustrialResilience
