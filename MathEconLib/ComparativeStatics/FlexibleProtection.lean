/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ComparativeStatics.ContingencyReserve

/-!
# Choosing among tied protection plans

First install a minimum-cost shield for the current shocks. A forecast revision
then reveals a new family of shocks. Buy one augmentation for that family before
the actual shock occurs. Compare the least worst-case reserve with the benchmark
where the planner knows the revision when breaking the initial tie.
-/

@[expose] public section

namespace MathEconLib.ComparativeStatics.IndustrialResilience

open Finset

variable {ι : Type*} [DecidableEq ι] [Fintype ι] (exposed : Finset ι → Finset ι)
  (current : Finset (Finset ι)) (essential : Finset ι)
  {R : Type*} [AddCommMonoid R] [LinearOrder R] (price : ι → R)
  {menu : Finset (Finset (Finset ι))} (hne : menu.Nonempty)

/-- There is always a cost-minimizing initial shield. -/
theorem optimalShields_nonempty : (optimalShields exposed current essential price).Nonempty := by
  obtain ⟨s, hs, he⟩ := robustCost_attained exposed current essential price
  exact ⟨s, mem_filter.mpr ⟨(mem_robustPlans exposed current essential _).mpr hs, he⟩⟩

include hne in
/-- Some forecast revision attains the largest additional bill for an installed shield. -/
theorem exists_worst_revision (s : Finset ι) :
    ∃ f ∈ menu, ∀ g ∈ menu, reserveCost exposed g essential s price ≤
      reserveCost exposed f essential s price := by
  obtain ⟨f, hf, he⟩ :=
    exists_mem_eq_sup' hne (fun g => reserveCost exposed g essential s price)
  exact ⟨f, hf, fun g hg =>
    (le_sup' (fun a => reserveCost exposed a essential s price) hg).trans_eq he⟩

/-- Worst additional expenditure for a fixed initial shield. -/
def worstReserve (h : menu.Nonempty) (s : Finset ι) : R :=
  menu.sup' h fun g => reserveCost exposed g essential s price

/-- Smallest worst-case reserve when breaking today's tie before seeing the revision. -/
def flexibleCost (h : menu.Nonempty) : R :=
  (optimalShields exposed current essential price).inf'
    (optimalShields_nonempty exposed current essential price)
    (worstReserve exposed essential price h)

/-- All current optima that minimize worst-case additional spending. -/
def flexiblePlans (h : menu.Nonempty) : Finset (Finset ι) :=
  (optimalShields exposed current essential price).filter fun s =>
    worstReserve exposed essential price h s = flexibleCost exposed current essential price h

/-- Worst reserve if the tie can instead be broken after observing the revision. -/
def informedCost (h : menu.Nonempty) : R :=
  menu.sup' h fun g => (optimalShields exposed current essential price).inf'
    (optimalShields_nonempty exposed current essential price)
    (fun s => reserveCost exposed g essential s price)

include hne

/-- At least one current optimum minimizes the worst reserve. -/
theorem flexiblePlans_nonempty : (flexiblePlans exposed current essential price hne).Nonempty := by
  obtain ⟨s, hs, he⟩ := exists_mem_eq_inf'
    (optimalShields_nonempty exposed current essential price)
    (worstReserve exposed essential price hne)
  exact ⟨s, mem_filter.mpr ⟨hs, he.symm⟩⟩

/-- A tied plan is optimal exactly when every rival has a revision costing at least
as much as this plan's worst revision. The witness may depend on the rival. -/
theorem mem_flexiblePlans_iff (s : Finset ι) :
    s ∈ flexiblePlans exposed current essential price hne ↔
      s ∈ optimalShields exposed current essential price ∧
        ∀ t ∈ optimalShields exposed current essential price, ∃ g ∈ menu,
          worstReserve exposed essential price hne s ≤
            reserveCost exposed g essential t price := by
  rw [flexiblePlans, mem_filter]
  refine and_congr_right fun hs => ?_
  have h : flexibleCost exposed current essential price hne ≤
      worstReserve exposed essential price hne s :=
    inf'_le _ hs
  rw [le_antisymm_iff, and_iff_left h, flexibleCost, le_inf'_iff]
  simp only [worstReserve, le_sup'_iff]

/-- With monotone propagation, one initial plan works across revisions. The
augmentation may depend on the forecast, but must cover every shock it lists. -/
theorem flexibleCost_le_iff (hm : Monotone exposed) (budget : R) :
    flexibleCost exposed current essential price hne ≤ budget ↔
      ∃ s ∈ optimalShields exposed current essential price, ∀ g ∈ menu,
        ∃ d, Disjoint s d ∧
          (∀ a ∈ g, Disjoint essential (failures exposed a (s ∪ d))) ∧
          ∑ i ∈ d, price i ≤ budget := by
  simp only [flexibleCost, inf'_le_iff, worstReserve, sup'_le_iff,
    reserveCost_le_iff exposed _ essential _ price hm]

/-- Knowing the revision before breaking a tie can only reduce the required reserve. -/
theorem informedCost_le_flexibleCost :
    informedCost exposed current essential price hne ≤
      flexibleCost exposed current essential price hne := by
  apply sup'_le
  intro g hg
  apply le_inf'
  intro s hs
  exact (inf'_le (fun t => reserveCost exposed g essential t price) hs).trans
    (le_sup' (fun a => reserveCost exposed a essential s price) hg)

/-- Early information has zero value precisely when one current optimum meets
the informed budget in every revision. -/
theorem flexibleCost_eq_informedCost_iff :
    flexibleCost exposed current essential price hne =
      informedCost exposed current essential price hne ↔
      ∃ s ∈ optimalShields exposed current essential price, ∀ g ∈ menu,
        reserveCost exposed g essential s price ≤
          informedCost exposed current essential price hne := by
  rw [le_antisymm_iff, and_iff_left
    (informedCost_le_flexibleCost exposed current essential price hne)]
  simp only [flexibleCost, inf'_le_iff, worstReserve, sup'_le_iff]

/-- Under monotone propagation, one stress forecast that dominates all other
revisions eliminates the value of early information. Choose an initial optimum
that minimizes the additional bill for this stress forecast. -/
theorem flexibleCost_eq_informedCost_of_dominant (hm : Monotone exposed)
    {stress : Finset (Finset ι)} (hs : stress ∈ menu)
    (hc : ∀ g ∈ menu, ∀ a ∈ g, ∃ b ∈ stress, a ⊆ b) :
    flexibleCost exposed current essential price hne =
      informedCost exposed current essential price hne := by
  obtain ⟨s, hi, he⟩ := exists_mem_eq_inf'
    (optimalShields_nonempty exposed current essential price)
    (fun t => reserveCost exposed stress essential t price)
  apply (flexibleCost_eq_informedCost_iff exposed current essential price hne).mpr
  refine ⟨s, hi, fun g hg => ?_⟩
  have h : reserveCost exposed g essential s price ≤
      reserveCost exposed stress essential s price :=
    robustCost_le_of_dominated exposed g essential _ hm stress (hc g hg)
  exact h.trans (he.ge.trans (le_sup' (fun a =>
    (optimalShields exposed current essential price).inf'
      (optimalShields_nonempty exposed current essential price)
      (fun u => reserveCost exposed a essential u price)) hs))

/-- With monotone propagation and nonnegative fixed prices, the cost of committing
early is at most the entire initial bill, even for arbitrary forecast revisions. -/
theorem flexibleCost_le_add_informedCost [AddLeftMono R] (hm : Monotone exposed)
    (hp : ∀ i, 0 ≤ price i) :
    flexibleCost exposed current essential price hne ≤
      robustCost exposed current essential price +
        informedCost exposed current essential price hne := by
  obtain ⟨s, hs⟩ := optimalShields_nonempty exposed current essential price
  refine (inf'_le (worstReserve exposed essential price hne) hs).trans ?_
  apply sup'_le
  intro g hg
  obtain ⟨t, ht, he⟩ := exists_mem_eq_inf'
    (optimalShields_nonempty exposed current essential price)
    (fun t => reserveCost exposed g essential t price)
  have hi : reserveCost exposed g essential t price ≤
      informedCost exposed current essential price hne :=
    he.ge.trans (le_sup' (fun a => (optimalShields exposed current essential price).inf'
      (optimalShields_nonempty exposed current essential price)
      (fun u => reserveCost exposed a essential u price)) hg)
  have hb : ∑ i ∈ t, price i = robustCost exposed current essential price :=
    (mem_filter.mp ht).2
  refine (reserveCost_le_robustCost exposed g essential s price hp).trans
    ((robustCost_le_installed_add_reserve exposed g essential t price hm).trans ?_)
  rw [hb]
  exact add_le_add_right hi _

end MathEconLib.ComparativeStatics.IndustrialResilience
