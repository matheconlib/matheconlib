/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ComparativeStatics.RobustResilience

/-!
# Contingency funding with irreversible protection

Installed protection stays in service and earns no refund. One additional shield
must be purchased before the shock is revealed. Pricing installed firms at zero
lets the existing robust planner compute the exact amount of fresh funding.
-/

@[expose] public section

namespace MathEconLib.ComparativeStatics.IndustrialResilience

open Finset

variable {ι : Type*} [DecidableEq ι] [Fintype ι] (exposed : Finset ι → Finset ι)
  (shocks : Finset (Finset ι)) (essential installed : Finset ι)
  {R : Type*} [AddCommMonoid R] [LinearOrder R] (price : ι → R)

/-- Minimum new expenditure with installed firms already protected. -/
def reserveCost : R :=
  robustCost exposed shocks essential (fun i => if i ∉ installed then price i else 0)

/-- With monotone propagation, an optimal augmentation exists and never repurchases
an installed protection. -/
theorem reserveCost_attained (hm : Monotone exposed) :
    ∃ d, Disjoint installed d ∧
      (∀ a ∈ shocks, Disjoint essential (failures exposed a (installed ∪ d))) ∧
      ∑ i ∈ d, price i = reserveCost exposed shocks essential installed price := by
  obtain ⟨s, hs, he⟩ := robustCost_attained exposed shocks essential
    (fun i => if i ∉ installed then price i else 0)
  refine ⟨s \ installed, disjoint_sdiff, ?_, ?_⟩
  · rw [union_sdiff_self_eq_union]
    exact fun a ha => (hs a ha).mono_right (failures_anti exposed a hm (subset_union_right))
  · rw [sdiff_eq_filter, sum_filter]
    exact he

/-- Every feasible final shield pays at least the reserve on its uninstalled firms. -/
theorem reserveCost_le {s : Finset ι}
    (hs : ∀ a ∈ shocks, Disjoint essential (failures exposed a s)) :
    reserveCost exposed shocks essential installed price ≤ ∑ i ∈ s \ installed, price i := by
  rw [sdiff_eq_filter, sum_filter]
  exact robustCost_le exposed shocks essential _ hs

/-- Under monotone propagation, the reserve is the exact budget threshold for a
single disjoint augmentation chosen before the shock. -/
theorem reserveCost_le_iff (hm : Monotone exposed) (budget : R) :
    reserveCost exposed shocks essential installed price ≤ budget ↔
      ∃ d, Disjoint installed d ∧
        (∀ a ∈ shocks, Disjoint essential (failures exposed a (installed ∪ d))) ∧
        ∑ i ∈ d, price i ≤ budget := by
  constructor
  · intro h
    obtain ⟨d, hd, hs, he⟩ := reserveCost_attained exposed shocks essential installed price hm
    exact ⟨d, hd, hs, he.trans_le h⟩
  · rintro ⟨d, hd, hs, hc⟩
    have h := reserveCost_le exposed shocks essential installed price hs
    rw [union_sdiff_left, sdiff_eq_self_of_disjoint hd.symm] at h
    exact h.trans hc

/-- With monotone propagation, optimizing from scratch gives a lower bound on the
total cost of retaining installed firms and completing the plan. -/
theorem robustCost_le_installed_add_reserve (hm : Monotone exposed) :
    robustCost exposed shocks essential price ≤
      (∑ i ∈ installed, price i) + reserveCost exposed shocks essential installed price := by
  obtain ⟨d, hd, hs, he⟩ := reserveCost_attained exposed shocks essential installed price hm
  refine (robustCost_le exposed shocks essential price hs).trans_eq ?_
  rw [sum_union hd, he]

/-- When installed protection handles the original shocks, a common cover of all
revisions bounds the reserve. Monotone propagation suffices for this certificate. -/
theorem reserveCost_le_cover (hm : Monotone exposed)
    (old : Finset (Finset ι)) (extra : Finset ι)
    (hs : ∀ a ∈ old, Disjoint essential (failures exposed a installed))
    (hc : ∀ b ∈ shocks, ∃ a ∈ old, b \ a ⊆ extra) :
    reserveCost exposed shocks essential installed price ≤
      ∑ i ∈ extra \ installed, price i := by
  rw [← union_sdiff_left installed extra]
  apply reserveCost_le
  intro b hb
  obtain ⟨a, ha, hab⟩ := hc b hb
  exact safe_union_of_sdiff_subset exposed a essential hm (hs a ha) hab

variable [AddLeftMono R]

/-- For monotone propagation and nonnegative prices the cheapest completion is
the least cost of the uninstalled part of a joint boundary. -/
theorem reserveCost_isLeast (hm : Monotone exposed) (hp : ∀ i, 0 ≤ price i) :
    IsLeast {c : R | ∃ regions, (∀ a ∈ shocks, Disjoint essential (regions a)) ∧
      ∑ i ∈ jointBoundary exposed shocks regions \ installed, price i = c}
      (reserveCost exposed shocks essential installed price) := by
  simp only [sdiff_eq_filter, sum_filter]
  apply robustCost_isLeast exposed shocks essential _ hm
  intro i
  split
  · exact hp i
  · exact le_rfl

/-- Under monotone propagation, sunk cost plus the reserve equals the unconstrained
optimum exactly when some optimal common shield contains the installed firms. -/
theorem reserveCost_eq_iff (hm : Monotone exposed) :
    (∑ i ∈ installed, price i) + reserveCost exposed shocks essential installed price =
      robustCost exposed shocks essential price ↔
      ∃ s ∈ optimalShields exposed shocks essential price, installed ⊆ s := by
  obtain ⟨d, hd, hs, he⟩ := reserveCost_attained exposed shocks essential installed price hm
  have hbill : ∑ i ∈ installed ∪ d, price i =
      (∑ i ∈ installed, price i) + reserveCost exposed shocks essential installed price := by
    rw [sum_union hd, he]
  constructor
  · intro h
    exact ⟨installed ∪ d, mem_filter.mpr
      ⟨(mem_robustPlans exposed shocks essential _).mpr hs, hbill.trans h⟩, subset_union_left⟩
  · rintro ⟨s, h, hi⟩
    obtain ⟨ht, hc⟩ := mem_filter.mp h
    have hb := reserveCost_le exposed shocks essential installed price
      ((mem_robustPlans exposed shocks essential _).mp ht)
    refine le_antisymm ((add_le_add_right hb _).trans_eq ?_)
      ((robustCost_le exposed shocks essential price hs).trans_eq hbill)
    rw [add_comm, sum_sdiff hi]
    exact hc

/-- At nonnegative prices the reserve never exceeds the cost of starting afresh. -/
theorem reserveCost_le_robustCost (hp : ∀ i, 0 ≤ price i) :
    reserveCost exposed shocks essential installed price ≤
      robustCost exposed shocks essential price := by
  obtain ⟨s, hs, he⟩ := robustCost_attained exposed shocks essential price
  exact (reserveCost_le exposed shocks essential installed price hs).trans
    ((sum_le_sum_of_subset_of_nonneg sdiff_subset (fun i _ _ => hp i)).trans_eq he)

/-- With fixed nonnegative prices and monotone propagation, retaining an old optimum
and completing it costs at most twice the new optimum if every old scenario is
contained in a new one. The bound allows arbitrary ties among old optima. -/
theorem installed_add_reserve_le_twice (hm : Monotone exposed) (hp : ∀ i, 0 ≤ price i)
    (old : Finset (Finset ι)) (hi : installed ∈ optimalShields exposed old essential price)
    (hc : ∀ a ∈ old, ∃ b ∈ shocks, a ⊆ b) :
    (∑ i ∈ installed, price i) + reserveCost exposed shocks essential installed price ≤
      robustCost exposed shocks essential price + robustCost exposed shocks essential price := by
  have h : ∑ i ∈ installed, price i = robustCost exposed old essential price :=
    (mem_filter.mp hi).2
  rw [h]
  exact add_le_add (robustCost_le_of_dominated exposed old essential price hm shocks hc)
    (reserveCost_le_robustCost exposed shocks essential installed price hp)

end MathEconLib.ComparativeStatics.IndustrialResilience
