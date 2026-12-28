/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ComparativeStatics.FlexibleProtection

/-!
# Lifetime protection costs under irreversible investment

A planner may choose any shield that protects the essential firms today.
After the forecast is revised the planner pays for one common augmentation
before observing the actual shock. Prices remain fixed across both stages.
-/

@[expose] public section

namespace MathEconLib.ComparativeStatics.IndustrialResilience

open Finset

variable {ι : Type*} [DecidableEq ι] [Fintype ι] (exposed : Finset ι → Finset ι)
  (current : Finset (Finset ι)) (essential : Finset ι)
  {R : Type*} [AddCommMonoid R] [LinearOrder R] (price : ι → R)
  {menu : Finset (Finset (Finset ι))} (hne : menu.Nonempty)

/-- Initial expenditure plus the worst additional bill over possible forecasts. -/
def lifetimeBill (h : menu.Nonempty) (s : Finset ι) : R :=
  (∑ i ∈ s, price i) + worstReserve exposed essential price h s

/-- Minimum lifetime bill among all shields safe today. -/
def strategicCost (h : menu.Nonempty) : R :=
  (robustPlans exposed current essential).inf' (robustPlans_nonempty exposed current essential)
    (lifetimeBill exposed essential price h)

/-- All lifetime minimizers, retaining ties. -/
def strategicPlans (h : menu.Nonempty) : Finset (Finset ι) :=
  (robustPlans exposed current essential).filter fun s =>
    lifetimeBill exposed essential price h s = strategicCost exposed current essential price h

include hne

/-- Some currently safe plan attains the minimum. -/
theorem strategicPlans_nonempty :
    (strategicPlans exposed current essential price hne).Nonempty := by
  obtain ⟨s, hs, he⟩ := exists_mem_eq_inf' (robustPlans_nonempty exposed current essential)
    (lifetimeBill exposed essential price hne)
  exact ⟨s, mem_filter.mpr ⟨hs, he.symm⟩⟩

/-- Even the best tie-break among cheapest current plans can only match or
exceed the cost of unrestricted planning. -/
theorem strategicCost_le_flexibleBill :
    strategicCost exposed current essential price hne ≤
      robustCost exposed current essential price +
        flexibleCost exposed current essential price hne := by
  obtain ⟨s, hs⟩ := flexiblePlans_nonempty exposed current essential price hne
  obtain ⟨ho, hw⟩ := mem_filter.mp hs
  obtain ⟨hr, hc⟩ := mem_filter.mp ho
  have h : strategicCost exposed current essential price hne ≤
      lifetimeBill exposed essential price hne s := inf'_le _ hr
  rwa [lifetimeBill, hc, hw] at h

variable [AddLeftMono R]

/-- Under monotone propagation, a lifetime budget suffices exactly when a single
safe initial plan allows an affordable completion for each possible forecast. -/
theorem strategicCost_le_iff (hm : Monotone exposed) (budget : R) :
    strategicCost exposed current essential price hne ≤ budget ↔
      ∃ s ∈ robustPlans exposed current essential, ∀ g ∈ menu,
        ∃ t, s ⊆ t ∧ t ∈ robustPlans exposed g essential ∧ ∑ i ∈ t, price i ≤ budget := by
  rw [strategicCost, inf'_le_iff]
  constructor
  · rintro ⟨s, hs, hb⟩
    refine ⟨s, hs, fun g hg => ?_⟩
    obtain ⟨d, hd, ht, he⟩ := reserveCost_attained exposed g essential s price hm
    refine ⟨s ∪ d, subset_union_left, (mem_robustPlans exposed g essential _).mpr ht, ?_⟩
    rw [sum_union hd, he]
    exact (add_le_add_right (le_sup' (fun a => reserveCost exposed a essential s price) hg)
      _).trans hb
  · rintro ⟨s, hs, h⟩
    refine ⟨s, hs, ?_⟩
    obtain ⟨g, hg, he⟩ := exists_mem_eq_sup' hne (fun a => reserveCost exposed a essential s price)
    obtain ⟨t, hst, ht, hb⟩ := h g hg
    rw [lifetimeBill, worstReserve, he]
    have hle := reserveCost_le exposed g essential s price
      ((mem_robustPlans exposed g essential t).mp ht)
    refine (add_le_add_right hle _).trans ?_
    rw [add_comm, sum_sdiff hst]
    exact hb

/-- With monotone propagation and fixed prices any extra installations can be
deferred. Enlarging a shield cannot strictly lower its lifetime bill. -/
theorem lifetimeBill_mono (hm : Monotone exposed) :
    Monotone (lifetimeBill exposed essential price hne) := by
  intro s t hst
  obtain ⟨g, hg, he⟩ := exists_mem_eq_sup' hne (fun a => reserveCost exposed a essential s price)
  obtain ⟨d, hd, hs, hc⟩ := reserveCost_attained exposed g essential t price hm
  have hsub : s ⊆ t ∪ d := hst.trans subset_union_left
  have hb := reserveCost_le exposed g essential s price hs
  rw [lifetimeBill, worstReserve, he, lifetimeBill, worstReserve]
  refine (add_le_add_right hb _).trans ?_
  rw [add_comm, sum_sdiff hsub, sum_union hd, hc]
  exact add_le_add_right (le_sup' (fun a => reserveCost exposed a essential t price) hg) _

/-- Under monotone propagation an inclusion-minimal currently safe plan attains
the lifetime optimum, including when some firms cost nothing to protect. -/
theorem exists_minimal_strategicPlan (hm : Monotone exposed) :
    ∃ s ∈ strategicPlans exposed current essential price hne,
      ∀ t ∈ robustPlans exposed current essential, t ⊆ s → s ⊆ t := by
  obtain ⟨s, hs, hmin⟩ := exists_min_image _ Finset.card
    (strategicPlans_nonempty exposed current essential price hne)
  refine ⟨s, hs, fun t ht hts => ?_⟩
  have he := (mem_filter.mp hs).2
  have hopt : t ∈ strategicPlans exposed current essential price hne :=
    mem_filter.mpr ⟨ht, le_antisymm ((lifetimeBill_mono exposed essential price hne hm hts).trans_eq
      he) (inf'_le _ ht)⟩
  by_contra h
  exact (not_lt_of_ge (hmin t hopt)) (card_lt_card ⟨hts, h⟩)

/-- Allowing a higher initial bill strictly improves on the best tie-break exactly
when no cheapest initial plan minimizes lifetime expenditure. -/
theorem strategicCost_lt_iff_disjoint :
    strategicCost exposed current essential price hne <
        robustCost exposed current essential price +
        flexibleCost exposed current essential price hne ↔
      Disjoint (optimalShields exposed current essential price)
        (strategicPlans exposed current essential price hne) := by
  rw [Finset.disjoint_left]
  constructor
  · intro h s ho hs
    have he := (mem_filter.mp hs).2
    have hc := (mem_filter.mp ho).2
    rw [lifetimeBill, hc] at he
    have hw : flexibleCost exposed current essential price hne ≤
        worstReserve exposed essential price hne s := inf'_le _ ho
    exact (not_le_of_gt h) ((add_le_add_right hw _).trans_eq he)
  · intro hd
    refine lt_of_le_of_ne (strategicCost_le_flexibleBill exposed current essential price hne) ?_
    intro he
    obtain ⟨s, hs⟩ := flexiblePlans_nonempty exposed current essential price hne
    obtain ⟨ho, hw⟩ := mem_filter.mp hs
    obtain ⟨hr, hc⟩ := mem_filter.mp ho
    apply hd ho
    refine mem_filter.mpr ⟨hr, ?_⟩
    rw [lifetimeBill, hc, hw, he]

/-- Each revision imposes a lower bound equal to the cost of covering today's
and that revision's shocks together, assuming monotone propagation. -/
theorem jointCost_le_strategicCost (hm : Monotone exposed)
    {g : Finset (Finset ι)} (hg : g ∈ menu) :
    robustCost exposed (current ∪ g) essential price ≤
      strategicCost exposed current essential price hne := by
  obtain ⟨s, hs, h⟩ := (strategicCost_le_iff exposed current essential price hne hm _).mp le_rfl
  obtain ⟨t, hst, ht, hb⟩ := h g hg
  refine (robustCost_le exposed (current ∪ g) essential price (s := t) ?_).trans hb
  intro a ha
  rcases mem_union.mp ha with ha | ha
  · exact ((mem_robustPlans exposed current essential s).mp hs a ha).mono_right
      (failures_anti exposed a hm hst)
  · exact (mem_robustPlans exposed g essential t).mp ht a ha

/-- If one listed family contains every other revision, the joint bound is exact.
Monotone propagation allows the joint optimizer to be installed immediately. -/
theorem strategicCost_eq_jointCost (hm : Monotone exposed)
    {g : Finset (Finset ι)} (hg : g ∈ menu) (hmax : ∀ f ∈ menu, f ⊆ g) :
    strategicCost exposed current essential price hne =
      robustCost exposed (current ∪ g) essential price := by
  refine le_antisymm ?_ (jointCost_le_strategicCost exposed current essential price hne hm hg)
  obtain ⟨s, hs, he⟩ := robustCost_attained exposed (current ∪ g) essential price
  apply (strategicCost_le_iff exposed current essential price hne hm _).mpr
  refine ⟨s, (mem_robustPlans exposed current essential s).mpr
    (fun a ha => hs a (mem_union_left _ ha)), fun f hf => ?_⟩
  exact ⟨s, Subset.rfl, (mem_robustPlans exposed f essential s).mpr
    (fun a ha => hs a (mem_union_right _ (hmax f hf ha))), he.le⟩

/-- With nonnegative fixed prices and monotone propagation, any cheapest current
plan costs at most twice the strategic optimum after the worst revision. -/
theorem lifetimeBill_le_twice (hm : Monotone exposed) (hp : ∀ i, 0 ≤ price i)
    {s : Finset ι} (hs : s ∈ optimalShields exposed current essential price) :
    lifetimeBill exposed essential price hne s ≤
      strategicCost exposed current essential price hne +
        strategicCost exposed current essential price hne := by
  obtain ⟨t, ht, h⟩ := (strategicCost_le_iff exposed current essential price hne hm _).mp le_rfl
  obtain ⟨g, hg, he⟩ := exists_mem_eq_sup' hne (fun a => reserveCost exposed a essential s price)
  obtain ⟨u, htu, hu, hb⟩ := h g hg
  rw [lifetimeBill, worstReserve, he, (mem_filter.mp hs).2]
  apply add_le_add
  · exact (robustCost_le exposed current essential price
      ((mem_robustPlans exposed current essential t).mp ht)).trans
      ((sum_le_sum_of_subset_of_nonneg htu (fun i _ _ => hp i)).trans hb)
  · exact (reserveCost_le_robustCost exposed g essential s price hp).trans
      ((robustCost_le exposed g essential price
        ((mem_robustPlans exposed g essential u).mp hu)).trans hb)

end MathEconLib.ComparativeStatics.IndustrialResilience
