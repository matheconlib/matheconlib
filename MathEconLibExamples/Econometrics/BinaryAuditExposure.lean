/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Econometrics.Identification
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Fiscal exposure from boundedly corrupted block-level audit reports

A finite set of independently variable binary eligibility flags, one per
calibrated block, determines a signed total payment. The observed flags may
differ in at most k blocks. We compute the exact identified set, not a
convex relaxation: an admissible change flips a subset of at most k flags.

This is an independent native consumer of the WaveLib measurement ideas
(CosetProbes, revision 8745c4b0e90ecbe68b8e391dbac4f1e3d49ce264, and
AdversarialReports, candidate ba3584fca8b35cef892c107a25f14e2b485799e9).
Only Mathlib's Hamming distance and MEL's native identifiedSet are imported.
The radius is on received block-level flags; no stochastic error law,
causal identification, or claim about raw individual probes is made.
-/

@[expose] public section
namespace MathEconLib.Examples.Econometrics.BinaryAuditExposure

open MathEconLib.Identification
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Signed expenditure increment in each eligible block. -/
noncomputable def exposure (cost : I → ℝ) (flags : I → Bool) : ℝ :=
  ∑ i, if flags i then cost i else 0

/-- The candidate true/received flags must obey the common error budget. -/
def models (k : ℕ) : Set ((I → Bool) × (I → Bool)) :=
  {p | hammingDist p.1 p.2 ≤ k}

/-- Toggle precisely the blocks in a specified finite set. -/
def flip (received : I → Bool) (s : Finset I) (i : I) : Bool :=
  if i ∈ s then !(received i) else received i

/-- A change in a previously true flag subtracts its signed fiscal increment. -/
noncomputable def flipGain (cost : I → ℝ) (received : I → Bool) (i : I) : ℝ :=
  if received i then -cost i else cost i

omit [DecidableEq I] in
/-- The native observation is the second component of a model. -/
noncomputable def exposureSet (cost : I → ℝ) (k : ℕ) (received : I → Bool) : Set ℝ :=
  identifiedSet (models k) Prod.snd (exposure cost ∘ Prod.fst) received

theorem hamming_flip (received : I → Bool) (s : Finset I) :
    hammingDist (flip received s) received = s.card := by
  unfold hammingDist
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : i ∈ s <;> cases e : received i <;> simp [flip, h, e]

/-- Every compatible Boolean vector is the result of exactly its disagreement mask. -/
theorem flip_disagreement (actual received : I → Bool) :
    flip received (Finset.univ.filter (fun i => actual i ≠ received i)) = actual := by
  funext i
  cases ha : actual i <;> cases hr : received i <;> simp [flip, ha, hr]

theorem exposure_flip (cost : I → ℝ) (received : I → Bool) (s : Finset I) :
    exposure cost (flip received s) =
      exposure cost received + ∑ i ∈ s, flipGain cost received i := by
  have hfilter : Finset.univ.filter (fun i => i ∈ s) = s := by
    ext i
    simp
  have hsum :
      (∑ i, if i ∈ s then flipGain cost received i else 0) =
        ∑ i ∈ s, flipGain cost received i := by
    rw [← Finset.sum_filter, hfilter]
  unfold exposure
  calc
    _ = ∑ i, ((if received i then cost i else 0) +
        (if i ∈ s then flipGain cost received i else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i ∈ s <;> cases e : received i <;> simp [flip, flipGain, h, e]
    _ = _ := by rw [Finset.sum_add_distrib, hsum]

omit [DecidableEq I] in
/-- Sharp finite image, with no impossible intermediate values inserted.
All budget-feasible flip subsets supply actual compatible models. -/
theorem mem_exposureSet_iff (cost : I → ℝ) (k : ℕ) (received : I → Bool) (y : ℝ) :
    y ∈ exposureSet cost k received ↔
      ∃ s : Finset I, s.card ≤ k ∧ y = exposure cost received +
        ∑ i ∈ s, flipGain cost received i := by
  classical
  unfold exposureSet
  rw [mem_identifiedSet]
  constructor
  · rintro ⟨⟨actual, z⟩, hm, he, ht⟩
    change z = received at he
    subst z
    change hammingDist actual received ≤ k at hm
    change exposure cost actual = y at ht
    let s := Finset.univ.filter (fun i => actual i ≠ received i)
    have hflip : flip received s = actual := flip_disagreement actual received
    refine ⟨s, hm, ?_⟩
    exact ht.symm.trans ((congrArg (exposure cost) hflip.symm).trans
      (exposure_flip cost received s))
  · rintro ⟨s, hs, rfl⟩
    refine ⟨(flip received s, received), ?_, rfl, exposure_flip cost received s⟩
    change hammingDist (flip received s) received ≤ k
    rw [hamming_flip]
    exact hs

omit [DecidableEq I] in
/-- The finite set of possible disagreement masks, including the empty mask. -/
def feasibleMasks (k : ℕ) : Finset (Finset I) :=
  Finset.univ.powerset.filter (fun s => s.card ≤ k)

omit [DecidableEq I] in
@[simp]
theorem mem_feasibleMasks (k : ℕ) (s : Finset I) :
    s ∈ feasibleMasks k ↔ s.card ≤ k := by
  classical
  simp [feasibleMasks]

omit [DecidableEq I] in
/-- The sharp lower and upper expenditure bounds are attained by actual masks.
This does not assert that the identified set fills their interval. -/
theorem exposure_extrema (cost : I → ℝ) (k : ℕ) (received : I → Bool) :
    ∃ lower upper : ℝ,
      lower ∈ exposureSet cost k received ∧ upper ∈ exposureSet cost k received ∧
      ∀ y ∈ exposureSet cost k received, lower ≤ y ∧ y ≤ upper := by
  classical
  let bill : Finset I → ℝ := fun s =>
    exposure cost received + ∑ i ∈ s, flipGain cost received i
  have hne : (feasibleMasks (I := I) k).Nonempty :=
    ⟨∅, (mem_feasibleMasks k ∅).mpr (by simp)⟩
  obtain ⟨lo, hlo, hmin⟩ := (feasibleMasks k).exists_min_image bill hne
  obtain ⟨hi, hhi, hmax⟩ := (feasibleMasks k).exists_max_image bill hne
  refine ⟨bill lo, bill hi, ?_, ?_, ?_⟩
  · exact (mem_exposureSet_iff cost k received _).mpr
      ⟨lo, (mem_feasibleMasks _ _).mp hlo, rfl⟩
  · exact (mem_exposureSet_iff cost k received _).mpr
      ⟨hi, (mem_feasibleMasks _ _).mp hhi, rfl⟩
  · intro y hy
    obtain ⟨s, hs, hy⟩ := (mem_exposureSet_iff cost k received y).mp hy
    change y = bill s at hy
    rw [hy]
    exact ⟨hmin s ((mem_feasibleMasks _ _).mpr hs), hmax s ((mem_feasibleMasks _ _).mpr hs)⟩

omit [DecidableEq I] in
/-- Every received report is feasible in this unrestricted binary block class.
Point identification for a positive error budget requires all exposure
increments to vanish. There is no claim that the full flags are identified. -/
theorem exposure_point_iff (cost : I → ℝ) (k : ℕ) (received : I → Bool) :
    IsPointIdentified (models k) Prod.snd (exposure cost ∘ Prod.fst) received ↔
      k = 0 ∨ ∀ i, cost i = 0 := by
  classical
  change (∃ t : ℝ, exposureSet cost k received = {t}) ↔ _
  constructor
  · rintro ⟨t, ht⟩
    by_cases hk : k = 0
    · exact Or.inl hk
    · right
      have hbase : exposure cost received ∈ exposureSet cost k received :=
        (mem_exposureSet_iff cost k received _).mpr ⟨∅, by simp, by simp⟩
      rw [ht, Set.mem_singleton_iff] at hbase
      intro i
      have hg : exposure cost received + flipGain cost received i ∈ exposureSet cost k received :=
        (mem_exposureSet_iff cost k received _).mpr
          ⟨{i}, by simpa using (show 1 ≤ k from by omega), by simp⟩
      rw [ht, Set.mem_singleton_iff] at hg
      have hz : flipGain cost received i = 0 := by linarith
      cases e : received i <;> simpa [flipGain, e] using hz
  · intro h
    refine ⟨exposure cost received, ?_⟩
    ext y
    rw [Set.mem_singleton_iff, mem_exposureSet_iff]
    constructor
    · rintro ⟨s, hs, rfl⟩
      have hz : (∑ i ∈ s, flipGain cost received i) = 0 := by
        rcases h with hk | hc
        · have he : s = ∅ := Finset.card_eq_zero.mp (by omega)
          simp [he]
        · simp [flipGain, hc]
      rw [hz, add_zero]
    · rintro rfl
      exact ⟨∅, by simp, by simp⟩

end MathEconLib.Examples.Econometrics.BinaryAuditExposure
