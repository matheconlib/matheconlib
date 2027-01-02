/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Indivisible information purchases

Each purchase reduces a common uncertainty measure by a fixed additive amount.
The finite 0–1 knapsack recursion retains an attaining subset at every step.
A price gives a separate upper bound even when indivisibility prevents equality.
See Kellerer, Pferschy and Pisinger, *Knapsack Problems* (2004).
-/

public section

namespace MathEconLib.Identification.InformationBudget

variable {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {s x : Finset ι} {c g : ι → K} {B v u p : K}

omit [IsStrictOrderedRing K] in
/-- Even with signed gains, a nonnegative budget admits a best purchase plan. -/
theorem attain (s : Finset ι) (c g : ι → K) (hB : 0 ≤ B) :
    ∃ v, IsGreatest ((fun t : Finset ι ↦ t.sum g) ''
      {t | t ⊆ s ∧ t.sum c ≤ B}) v := by
  classical
  let menu := s.powerset.filter fun t ↦ t.sum c ≤ B
  have hm : menu.Nonempty := ⟨∅, by simp [menu, hB]⟩
  obtain ⟨t, ht, hu⟩ := menu.exists_max_image (fun t ↦ t.sum g) hm
  refine ⟨t.sum g, ⟨t, ?_, rfl⟩, ?_⟩
  · simpa [menu] using ht
  · rintro _ ⟨y, hy, rfl⟩
    exact hu y (by simpa [menu] using hy)

omit [IsStrictOrderedRing K] in
/-- With no offers, buying nothing achieves the initial value of zero. -/
theorem empty (c g : ι → K) (hB : 0 ≤ B) :
    IsGreatest ((fun t : Finset ι ↦ t.sum g) '' {t | t ⊆ ∅ ∧ t.sum c ≤ B}) 0 := by
  refine ⟨⟨∅, by simp [hB], by simp⟩, ?_⟩
  rintro _ ⟨t, ⟨ht, _⟩, rfl⟩
  simp [Finset.subset_empty.mp ht]

section
variable [DecidableEq ι] {j : ι}

/-- The new offer is worth buying exactly when the take branch weakly beats
the skip branch. Both values include feasible witnesses. -/
theorem insert_affordable (hj : j ∉ s)
    (skip : IsGreatest ((fun t : Finset ι ↦ t.sum g) '' {t | t ⊆ s ∧ t.sum c ≤ B}) v)
    (take : IsGreatest ((fun t : Finset ι ↦ t.sum g) ''
      {t | t ⊆ s ∧ t.sum c ≤ B - c j}) u) :
    IsGreatest ((fun t : Finset ι ↦ t.sum g) ''
      {t | t ⊆ insert j s ∧ t.sum c ≤ B}) (max v (g j + u)) := by
  constructor
  · rcases le_total v (g j + u) with h | h
    · rw [max_eq_right h]
      obtain ⟨t, ⟨ht, hc⟩, rfl⟩ := take.1
      have hn : j ∉ t := fun h ↦ hj (ht h)
      refine ⟨insert j t, ⟨Finset.insert_subset_insert j ht, ?_⟩, Finset.sum_insert hn⟩
      rw [Finset.sum_insert hn]
      linarith
    · rw [max_eq_left h]
      obtain ⟨t, ⟨ht, hc⟩, rfl⟩ := skip.1
      exact ⟨t, ⟨ht.trans (Finset.subset_insert _ _), hc⟩, rfl⟩
  · rintro _ ⟨t, ⟨ht, hc⟩, rfl⟩
    have hs := Finset.subset_insert_iff.mp ht
    by_cases h : j ∈ t
    · have hb : (t.erase j).sum c ≤ B - c j := by
        linarith only [hc, t.sum_erase_add c h]
      have hu : (t.erase j).sum g ≤ u := take.2 ⟨_, ⟨hs, hb⟩, rfl⟩
      apply le_max_of_le_right
      linarith only [hu, t.sum_erase_add g h]
    · rw [Finset.erase_eq_of_notMem h] at hs
      exact le_max_of_le_left (skip.2 ⟨t, ⟨hs, hc⟩, rfl⟩)

/-- With nonnegative old costs, an unaffordable offer leaves the frontier unchanged. -/
theorem insert_expensive (hc : ∀ i ∈ s, 0 ≤ c i) (hj : B < c j)
    (skip : IsGreatest ((fun t : Finset ι ↦ t.sum g) '' {t | t ⊆ s ∧ t.sum c ≤ B}) v) :
    IsGreatest ((fun t : Finset ι ↦ t.sum g) '' {t | t ⊆ insert j s ∧ t.sum c ≤ B}) v := by
  obtain ⟨x, ⟨hx, hb⟩, rfl⟩ := skip.1
  refine ⟨⟨x, ⟨hx.trans (Finset.subset_insert _ _), hb⟩, rfl⟩, ?_⟩
  rintro _ ⟨t, ⟨ht, hB⟩, rfl⟩
  have hs := Finset.subset_insert_iff.mp ht
  have hn : j ∉ t := by
    intro h
    have he : 0 ≤ (t.erase j).sum c := Finset.sum_nonneg fun i hi ↦ hc i (hs hi)
    linarith only [he, t.sum_erase_add c h, hB, hj]
  rw [Finset.erase_eq_of_notMem hn] at hs
  exact skip.2 ⟨t, ⟨hs, hB⟩, rfl⟩

end

/-- Every nonnegative price bounds achievable uncertainty reduction by the
priced budget plus the positive net gains of all offers. -/
theorem price_bound (g : ι → K) (hx : x ⊆ s) (hb : x.sum c ≤ B) (hp : 0 ≤ p) :
    x.sum g ≤ p * B + ∑ i ∈ s, max 0 (g i - p * c i) := by
  have h : (∑ i ∈ x, (g i - p * c i)) ≤ ∑ i ∈ s, max 0 (g i - p * c i) :=
    (Finset.sum_le_sum fun i _ ↦ le_max_right _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hx fun _ _ _ ↦ le_max_left _ _)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  linarith only [h, mul_le_mul_of_nonneg_left hb hp]

/-- Buy all strictly profitable offers, reject all strictly unprofitable ones,
and exhaust the budget if the price is positive. Ties can go either way. -/
theorem optimal_of_price (hx : x ⊆ s) (hb : x.sum c ≤ B) (hp : 0 ≤ p)
    (bind : p * x.sum c = p * B)
    (buy : ∀ i ∈ x, p * c i ≤ g i) (pass : ∀ i ∈ s, i ∉ x → g i ≤ p * c i) :
    IsGreatest ((fun t : Finset ι ↦ t.sum g) '' {t | t ⊆ s ∧ t.sum c ≤ B}) (x.sum g) := by
  refine ⟨⟨x, ⟨hx, hb⟩, rfl⟩, ?_⟩
  rintro _ ⟨y, ⟨hy, hc⟩, rfl⟩
  apply (price_bound g hy hc hp).trans
  rw [← Finset.sum_subset hx (fun i hi hn ↦ max_eq_left (sub_nonpos.mpr (pass i hi hn)))]
  have he : (∑ i ∈ x, max 0 (g i - p * c i)) = ∑ i ∈ x, (g i - p * c i) :=
    Finset.sum_congr rfl fun i hi ↦ max_eq_right (sub_nonneg.mpr (buy i hi))
  rw [he, Finset.sum_sub_distrib, ← Finset.mul_sum, bind]
  linarith

end MathEconLib.Identification.InformationBudget
