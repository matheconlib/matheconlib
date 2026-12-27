/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ComparativeStatics.RobustResilience

/-!
# Industrial resilience with an advance warning

Choose an initial shield, observe a signal, then extend protection before the
shock hits. A response can depend only on the warning. Repair bills can depend
on the realized shock. We minimize the worst total bill while preserving all
essential firms, without assigning probabilities to shocks.

This extends the fixed-shield model in RobustResilience. The executable formula
enumerates initial shields and solves one finite problem per observed signal.
-/

@[expose] public section

namespace MathEconLib.ComparativeStatics.IndustrialResilience

open Finset

variable {ι Y R : Type*} [DecidableEq ι] [Fintype ι]
  (exposed : Finset ι → Finset ι)

/-- Charge only new protection at emergency rates. Terminal reconstruction
cannot restore uninterrupted service to an essential firm. -/
def recoveryBill [AddCommMonoid R] (early rush repair : ι → R)
    (initial finalShield shock : Finset ι) : R :=
  (∑ i ∈ initial, early i) + (∑ i ∈ finalShield \ initial, rush i) +
    ∑ i ∈ failures exposed shock finalShield, repair i

variable (shocks : Finset (Finset ι)) (essential : Finset ι)
  [DecidableEq Y] (signal : Finset ι → Y)

/-- Shocks consistent with a warning. -/
def warningCell (y : Y) : Finset (Finset ι) := shocks.filter fun a => signal a = y

omit [DecidableEq ι] [Fintype ι] in
/-- Every warning in the image has a possible realization. -/
theorem warningCell_nonempty {y : Y} (hy : y ∈ shocks.image signal) :
    (warningCell shocks signal y).Nonempty := by
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
  exact ⟨a, mem_filter.mpr ⟨ha, rfl⟩⟩

/-- Safe final shields that respect all advance commitments. -/
def extensions (initial : Finset ι) (y : Y) : Finset (Finset ι) :=
  (robustPlans exposed (warningCell shocks signal y) essential).filter (initial ⊆ ·)

/-- Complete hardening remains available after every warning. -/
theorem extensions_nonempty (initial : Finset ι) (y : Y) :
    (extensions exposed shocks essential signal initial y).Nonempty := by
  refine ⟨univ, mem_filter.mpr ⟨?_, subset_univ _⟩⟩
  rw [mem_robustPlans]
  intro a _
  have h (d : Finset ι) : d \ univ ⊆ (∅ : Finset ι) :=
    fun i hi => False.elim ((mem_sdiff.mp hi).2 (mem_univ i))
  exact Disjoint.mono_right (ThresholdCascade.users_subset
    (fun d => exposed d \ univ) (fun _ _ _ => (h _).trans (empty_subset _))
    (h a) (h _) _) (disjoint_empty_right _)

variable [LinearOrder R] (bill : Finset ι → Finset ι → Finset ι → R)

/-- Least worst bill after a given warning and advance decision. -/
def warningCost (initial : Finset ι) {y : Y} (hy : y ∈ shocks.image signal) : R :=
  (extensions exposed shocks essential signal initial y).inf'
    (extensions_nonempty exposed shocks essential signal initial y) fun s =>
      (warningCell shocks signal y).sup' (warningCell_nonempty shocks signal hy)
        (bill initial s)

/-- Within a warning cell one extension must cover every compatible shock. -/
theorem warningCost_le_iff (initial : Finset ι) {y : Y} (hy : y ∈ shocks.image signal)
    (budget : R) :
    warningCost exposed shocks essential signal bill initial hy ≤ budget ↔
      ∃ s, initial ⊆ s ∧ ∀ a ∈ shocks, signal a = y →
        Disjoint essential (failures exposed a s) ∧ bill initial s a ≤ budget := by
  simp only [warningCost, inf'_le_iff, sup'_le_iff, extensions, mem_filter,
    mem_robustPlans, warningCell]
  constructor
  · rintro ⟨s, ⟨hs, hi⟩, hc⟩
    exact ⟨s, hi, fun a ha he => ⟨hs a ⟨ha, he⟩, hc a ⟨ha, he⟩⟩⟩
  · rintro ⟨s, hi, h⟩
    exact ⟨s, ⟨fun a ha => (h a ha.1 ha.2).1, hi⟩, fun a ha => (h a ha.1 ha.2).2⟩

/-- Advance choice, worst warning, best extension, worst compatible shock. -/
def adaptiveCost (hne : shocks.Nonempty) : R :=
  (univ : Finset ι).powerset.inf' ⟨∅, mem_powerset.mpr (empty_subset _)⟩ fun initial =>
    (shocks.image signal).attach.sup' (attach_nonempty_iff.mpr (hne.image signal))
      fun y => warningCost exposed shocks essential signal bill initial y.property

/-- Exact funding test. The policy is indexed by warnings, including when different
shocks give identical warnings. Unobserved warnings impose no service requirement. -/
theorem adaptiveCost_le_iff (hne : shocks.Nonempty) (budget : R) :
    adaptiveCost exposed shocks essential signal bill hne ≤ budget ↔
      ∃ initial : Finset ι, ∃ policy : Y → Finset ι, (∀ y, initial ⊆ policy y) ∧
        ∀ a ∈ shocks, Disjoint essential (failures exposed a (policy (signal a))) ∧
          bill initial (policy (signal a)) a ≤ budget := by
  unfold adaptiveCost
  refine (inf'_le_iff _).trans ?_
  simp only [sup'_le_iff, mem_attach, forall_true_left,
    mem_powerset, subset_univ, true_and, warningCost_le_iff]
  constructor
  · rintro ⟨initial, h⟩
    choose plan hi hs using h
    let policy := fun y => if hy : y ∈ shocks.image signal then plan ⟨y, hy⟩ else initial
    refine ⟨initial, policy, ?_, ?_⟩
    · intro y
      unfold policy
      split
      · exact hi _
      · exact Subset.rfl
    · intro a ha
      have hy := mem_image_of_mem signal ha
      simp only [policy, dite_eq_left hy]
      exact hs ⟨_, hy⟩ a ha rfl
  · rintro ⟨initial, policy, hi, hs⟩
    refine ⟨initial, fun y => ⟨policy y, hi y, ?_⟩⟩
    intro a ha he
    rw [← he]
    exact hs a ha

/-- An initial shield and a warning policy attain the budget, with some scenario
exhausting it. The construction works for arbitrary ordered bills. -/
theorem adaptiveCost_attained (hne : shocks.Nonempty) :
    ∃ initial : Finset ι, ∃ policy : Y → Finset ι, (∀ y, initial ⊆ policy y) ∧
      (∀ a ∈ shocks, Disjoint essential (failures exposed a (policy (signal a)))) ∧
      shocks.sup' hne (fun a => bill initial (policy (signal a)) a) =
        adaptiveCost exposed shocks essential signal bill hne := by
  obtain ⟨initial, policy, hi, hs⟩ :=
    (adaptiveCost_le_iff exposed shocks essential signal bill hne _).mp le_rfl
  refine ⟨initial, policy, hi, fun a ha => (hs a ha).1, le_antisymm ?_ ?_⟩
  · exact (sup'_le_iff hne _).mpr fun a ha => (hs a ha).2
  · exact (adaptiveCost_le_iff exposed shocks essential signal bill hne _).mpr
      ⟨initial, policy, hi, fun a ha =>
        ⟨(hs a ha).1, le_sup' (fun b => bill initial (policy (signal b)) b) ha⟩⟩

/-- A more informative warning weakly lowers required funding. It suffices to
recover the coarse warning on shocks that can actually occur. -/
theorem adaptiveCost_le_of_refinement {Z : Type*} [DecidableEq Z] (coarse : Finset ι → Z)
    (decode : Y → Z) (hd : ∀ a ∈ shocks, decode (signal a) = coarse a)
    (hne : shocks.Nonempty) :
    adaptiveCost exposed shocks essential signal bill hne ≤
      adaptiveCost exposed shocks essential coarse bill hne := by
  obtain ⟨initial, policy, hi, hs⟩ :=
    (adaptiveCost_le_iff exposed shocks essential coarse bill hne _).mp le_rfl
  apply (adaptiveCost_le_iff exposed shocks essential signal bill hne _).mpr
  refine ⟨initial, policy ∘ decode, fun y => hi _, fun a ha => ?_⟩
  simpa only [Function.comp_apply, hd a ha] using hs a ha

/-- For natural-number budgets, the savings from a finer warning give the largest
fixed fee that leaves a safe policy affordable under the old budget. -/
theorem warningFee_iff {Z : Type*} [DecidableEq Z] (coarse : Finset ι → Z)
    (decode : Y → Z) (hd : ∀ a ∈ shocks, decode (signal a) = coarse a)
    (charge : Finset ι → Finset ι → Finset ι → ℕ) (hne : shocks.Nonempty) (fee : ℕ) :
    fee ≤ adaptiveCost exposed shocks essential coarse charge hne -
        adaptiveCost exposed shocks essential signal charge hne ↔
      ∃ initial : Finset ι, ∃ policy : Y → Finset ι, (∀ y, initial ⊆ policy y) ∧
        ∀ a ∈ shocks, Disjoint essential (failures exposed a (policy (signal a))) ∧
          charge initial (policy (signal a)) a + fee ≤
            adaptiveCost exposed shocks essential coarse charge hne := by
  have hle := adaptiveCost_le_of_refinement exposed shocks essential signal charge
    coarse decode hd hne
  let old := adaptiveCost exposed shocks essential coarse charge hne
  constructor
  · intro h
    have hb : adaptiveCost exposed shocks essential signal charge hne ≤ old - fee := by
      unfold old
      omega
    obtain ⟨initial, policy, hi, hs⟩ :=
      (adaptiveCost_le_iff exposed shocks essential signal charge hne _).mp hb
    refine ⟨initial, policy, hi, fun a ha => ⟨(hs a ha).1, ?_⟩⟩
    have hc := (hs a ha).2
    unfold old at hc
    omega
  · rintro ⟨initial, policy, hi, hs⟩
    have hb : adaptiveCost exposed shocks essential signal charge hne + fee ≤ old := by
      obtain ⟨a, ha⟩ := id hne
      have hfee : fee ≤ old := (Nat.le_add_left _ _).trans (hs a ha).2
      have hc : adaptiveCost exposed shocks essential signal charge hne ≤ old - fee := by
        apply (adaptiveCost_le_iff exposed shocks essential signal charge hne _).mpr
        exact ⟨initial, policy, hi, fun b h => ⟨(hs b h).1, Nat.le_sub_of_add_le (hs b h).2⟩⟩
      omega
    exact Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact hb)

end MathEconLib.ComparativeStatics.IndustrialResilience
