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
# Least-cost containment of industrial failures

A firm hardened before a specified shock survives both direct disruption and
loss of suppliers. Other failures are irreversible. A planner wants to preserve
all essential firms, allowing losses elsewhere. For each proposed region of
allowable failures, protect the firms outside it exposed by the shock or by
loss of that entire region. The cheapest such boundary is optimal.

The dynamics use the monotone cascade of §19.3 of Easley and Kleinberg (2010),
*Networks, Crowds, and Markets*, with failure in place of adoption and permanent
immunity for hardened firms. The objective concerns one known shock.
-/

@[expose] public section

namespace MathEconLib.ComparativeStatics.IndustrialResilience

open Finset ThresholdCascade

variable {ι : Type*} [DecidableEq ι] (exposed : Finset ι → Finset ι) (shock : Finset ι)

/-- Firms outside a proposed failure region that must be shielded to make it closed. -/
def boundary (region : Finset ι) : Finset ι := (shock ∪ exposed region) \ region

/-- The boundary test is equivalent to initial containment and closure under propagation. -/
theorem boundary_subset_iff (region shield : Finset ι) :
    boundary exposed shock region ⊆ shield ↔
      shock \ shield ⊆ region ∧ exposed region \ shield ⊆ region := by
  simp only [boundary, subset_iff, mem_sdiff, mem_union]
  grind

/-- A firm outside the region needs protection exactly when directly struck or
when the total input it could lose to the region meets its failure threshold. -/
theorem mem_boundary_threshold {V : Type*} [AddCommMonoid V] [LinearOrder V]
    (input : ι → ι → V) (limit : ι → V) (region : Finset ι) (i : ι) [Fintype ι] :
    i ∈ boundary (threshold input limit) shock region ↔
      (i ∈ shock ∨ limit i ≤ ∑ j ∈ region, input i j) ∧ i ∉ region := by
  simp [boundary, threshold]

variable [Fintype ι]

/-- Unprotected firms that ultimately fail, including direct casualties. -/
def failures (shield : Finset ι) : Finset ι :=
  outcome (fun s => exposed s \ shield) (shock \ shield)

/-- Actual losses form the smallest region whose boundary has been protected. -/
theorem failures_least (hm : Monotone exposed) (shield : Finset ι) :
    IsLeast {d | boundary exposed shock d ⊆ shield} (failures exposed shock shield) := by
  have h : Monotone (fun s => exposed s \ shield) :=
    fun _ _ hst => sdiff_subset_sdiff (hm hst) Subset.rfl
  simp only [boundary_subset_iff]
  exact outcome_least _ h _

/-- Hardening more firms can only shrink the terminal set of failed firms. -/
theorem failures_anti (hm : Monotone exposed) : Antitone (failures exposed shock) := by
  intro s t h
  exact (failures_least exposed shock hm t).2
    (Subset.trans (failures_least exposed shock hm s).1 h)

/-- Static safety certificate. The region can overestimate the losses. -/
theorem safe_iff (hm : Monotone exposed) (essential shield : Finset ι) :
    Disjoint essential (failures exposed shock shield) ↔
      ∃ d, Disjoint essential d ∧ boundary exposed shock d ⊆ shield := by
  have least := failures_least exposed shock hm shield
  exact ⟨fun h => ⟨_, h, least.1⟩, fun ⟨_, hd, hb⟩ => hd.mono_right (least.2 hb)⟩

/-- Protecting just the boundary of actual losses leaves the same failures. -/
theorem prune (hm : Monotone exposed) (shield : Finset ι) :
    failures exposed shock (boundary exposed shock (failures exposed shock shield)) =
      failures exposed shock shield :=
  Subset.antisymm ((failures_least exposed shock hm _).2 Subset.rfl)
    (failures_anti exposed shock hm (failures_least exposed shock hm shield).1)

variable (essential : Finset ι) {R : Type*} [AddCommMonoid R] [LinearOrder R] (price : ι → R)

/-- All candidate shields obtained by enumerating subsets of nonessential firms. -/
def candidates : Finset (Finset ι) :=
  essentialᶜ.powerset.image (boundary exposed shock)

/-- Even if all firms are essential, the empty failure region is available. -/
theorem candidates_nonempty : (candidates exposed shock essential).Nonempty :=
  ⟨_, mem_image_of_mem _ (mem_powerset.mpr (empty_subset _))⟩

/-- Minimum boundary cost by finite enumeration. -/
def minimumProtection : R :=
  ((candidates exposed shock essential).image fun s => ∑ i ∈ s, price i).min'
    ((candidates_nonempty exposed shock essential).image _)

/-- An attaining shield preserves every essential firm. -/
theorem attained (hm : Monotone exposed) :
    ∃ s, Disjoint essential (failures exposed shock s) ∧
      ∑ i ∈ s, price i = minimumProtection exposed shock essential price := by
  have h := min'_mem _ ((candidates_nonempty exposed shock essential).image
    (fun s => ∑ i ∈ s, price i))
  obtain ⟨s, hs, he⟩ := mem_image.mp h
  obtain ⟨d, hd, rfl⟩ := mem_image.mp hs
  exact ⟨_, (safe_iff exposed shock hm essential _).mpr
    ⟨d, subset_compl_iff_disjoint_left.mp (mem_powerset.mp hd), Subset.rfl⟩, he⟩

/-- Any proposed safe region gives an upper bound without simulating failure. -/
theorem minimum_le_boundary {d : Finset ι} (hd : Disjoint essential d) :
    minimumProtection exposed shock essential price ≤ ∑ i ∈ boundary exposed shock d, price i :=
  min'_le _ _ (mem_image_of_mem _ (mem_image_of_mem _
    (mem_powerset.mpr (subset_compl_iff_disjoint_left.mpr hd))))

variable [AddLeftMono R]

/-- Every safe plan costs at least the cheapest boundary when prices are nonnegative. -/
theorem lower_bound (hm : Monotone exposed) (hp : ∀ i, 0 ≤ price i) {s : Finset ι}
    (hs : Disjoint essential (failures exposed shock s)) :
    minimumProtection exposed shock essential price ≤ ∑ i ∈ s, price i :=
  (minimum_le_boundary exposed shock essential price hs).trans
    (sum_le_sum_of_subset_of_nonneg (failures_least exposed shock hm s).1 fun i _ _ => hp i)

/-- Sharp funding threshold, including equality. -/
theorem budget_iff (hm : Monotone exposed) (hp : ∀ i, 0 ≤ price i) (budget : R) :
    minimumProtection exposed shock essential price ≤ budget ↔
      ∃ s, Disjoint essential (failures exposed shock s) ∧ ∑ i ∈ s, price i ≤ budget := by
  constructor
  · intro h
    obtain ⟨s, hs, he⟩ := attained exposed shock essential price hm
    exact ⟨s, hs, he.trans_le h⟩
  · rintro ⟨s, hs, hc⟩
    exact (lower_bound exposed shock essential price hm hp hs).trans hc

/-- At positive prices every optimum is precisely the boundary of its own terminal losses.
An extra protected firm would strictly increase spending. -/
theorem optimal_eq_boundary [AddLeftStrictMono R] (hm : Monotone exposed)
    (hp : ∀ i, 0 < price i) {s : Finset ι}
    (hs : Disjoint essential (failures exposed shock s))
    (he : ∑ i ∈ s, price i = minimumProtection exposed shock essential price) :
    s = boundary exposed shock (failures exposed shock s) := by
  let b := boundary exposed shock (failures exposed shock s)
  have hb : b ⊆ s := (failures_least exposed shock hm s).1
  refine Subset.antisymm ?_ hb
  intro i hi
  by_contra hn
  have hsub : insert i b ⊆ s := insert_subset hi hb
  have hle := sum_le_sum_of_subset_of_nonneg (f := price) hsub fun j _ _ => (hp j).le
  rw [sum_insert hn, he] at hle
  have hlt : ∑ j ∈ b, price j < price i + ∑ j ∈ b, price j := by
    simpa using add_lt_add_left (hp i) (∑ j ∈ b, price j)
  exact (not_lt_of_ge (minimum_le_boundary exposed shock essential price hs)) (hlt.trans_le hle)

/-- Enumerate every cheapest boundary, keeping ties. -/
def optimalBoundaries : Finset (Finset ι) :=
  (candidates exposed shock essential).filter fun s =>
    ∑ i ∈ s, price i = minimumProtection exposed shock essential price

/-- With positive prices this executable list contains exactly the optimal shields. -/
theorem mem_optimalBoundaries_iff [AddLeftStrictMono R] (hm : Monotone exposed)
    (hp : ∀ i, 0 < price i) (s : Finset ι) :
    s ∈ optimalBoundaries exposed shock essential price ↔
      Disjoint essential (failures exposed shock s) ∧
        ∑ i ∈ s, price i = minimumProtection exposed shock essential price := by
  rw [optimalBoundaries, mem_filter, candidates]
  constructor
  · rintro ⟨h, he⟩
    obtain ⟨d, hd, rfl⟩ := mem_image.mp h
    exact ⟨(safe_iff exposed shock hm essential _).mpr
      ⟨d, subset_compl_iff_disjoint_left.mp (mem_powerset.mp hd), Subset.rfl⟩, he⟩
  · rintro ⟨hs, he⟩
    exact ⟨mem_image.mpr ⟨_, mem_powerset.mpr (subset_compl_iff_disjoint_left.mpr hs),
      (optimal_eq_boundary exposed shock essential price hm hp hs he).symm⟩, he⟩

/-- Under monotone propagation, a safe shield remains safe for a revised shock if
the extra protection covers every newly hit firm. -/
theorem safe_union_of_sdiff_subset (hm : Monotone exposed) {s revised extra : Finset ι}
    (hs : Disjoint essential (failures exposed shock s)) (hc : revised \ shock ⊆ extra) :
    Disjoint essential (failures exposed revised (s ∪ extra)) := by
  obtain ⟨d, hd, hb⟩ := (safe_iff exposed shock hm essential s).mp hs
  refine (safe_iff exposed revised hm essential _).mpr ⟨d, hd, ?_⟩
  intro i hi
  obtain ⟨hi, hn⟩ := mem_sdiff.mp hi
  rcases mem_union.mp hi with ha | hx
  · by_cases ho : i ∈ shock
    · exact mem_union_left _ (hb (mem_sdiff.mpr ⟨mem_union_left _ ho, hn⟩))
    · exact mem_union_right _ (hc (mem_sdiff.mpr ⟨ha, ho⟩))
  · exact mem_union_left _ (hb (mem_sdiff.mpr ⟨mem_union_right _ hx, hn⟩))

/-- With monotone propagation and nonnegative prices, the extra budget is at most
the cost of protecting all newly hit firms. Neither shock need contain the other. -/
theorem minimumProtection_le_add_new (revised : Finset ι) (hm : Monotone exposed)
    (hp : ∀ i, 0 ≤ price i) :
    minimumProtection exposed revised essential price ≤
      minimumProtection exposed shock essential price + ∑ i ∈ revised \ shock, price i := by
  obtain ⟨s, hs, he⟩ := attained exposed shock essential price hm
  refine (lower_bound exposed revised essential price hm hp
    (safe_union_of_sdiff_subset exposed shock essential hm hs (Subset.rfl))).trans ?_
  rw [← he, ← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => hp i)

end MathEconLib.ComparativeStatics.IndustrialResilience
