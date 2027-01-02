/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Identification
public import Mathlib.Data.Finset.Card

/-!
# Poverty headcounts from bracketed incomes

The survey reports a closed band for each household. Income strictly below the
line counts as poor. With no cross-household restrictions, every intermediate
headcount is possible. Compare the interval-data setting of Manski and Tamer
(2002), *Inference on Regressions with Interval Data on a Regressor or Outcome*.
Here the target is a finite headcount, with no regression or sampling assumptions.
-/

public section

namespace MathEconLib.Identification.Poverty

variable {ι K : Type*} [LinearOrder K] {s : Finset ι} {l u y : ι → K} {z : K}

/-- Households below the line at the upper endpoint are certainly poor. -/
theorem sandwich (h : ∀ i ∈ s, l i ≤ y i ∧ y i ≤ u i) (z : K) :
    s.filter (fun i ↦ u i < z) ⊆ s.filter (fun i ↦ y i < z) ∧
    s.filter (fun i ↦ y i < z) ⊆ s.filter (fun i ↦ l i < z) := by
  constructor
  · intro i hi
    obtain ⟨hs, hu⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hs, lt_of_le_of_lt (h i hs).2 hu⟩
  · intro i hi
    obtain ⟨hs, hy⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hs, lt_of_le_of_lt (h i hs).1 hy⟩

/-- Every roster between the certain and possible poor can be realized by endpoints. -/
theorem realize (h : ∀ i ∈ s, l i ≤ u i) {r : Finset ι}
    (ha : s.filter (fun i ↦ u i < z) ⊆ r) (hb : r ⊆ s.filter (fun i ↦ l i < z)) :
    ∃ y : ι → K, (∀ i ∈ s, l i ≤ y i ∧ y i ≤ u i) ∧ s.filter (fun i ↦ y i < z) = r := by
  classical
  refine ⟨fun i ↦ if i ∈ r then l i else u i, ?_, ?_⟩
  · intro i hi
    by_cases hi' : i ∈ r <;> simp [hi', h i hi]
  · ext i
    rw [Finset.mem_filter]
    by_cases hi : i ∈ r
    · simp only [ite_eq_left hi]
      exact iff_of_true (Finset.mem_filter.mp (hb hi)) hi
    · simp only [ite_eq_right hi]
      exact iff_of_false (fun hx ↦ hi (ha (Finset.mem_filter.mpr hx))) hi

/-- Choose exactly the required number of ambiguous households. -/
theorem roster {a b : Finset ι} (hab : a ⊆ b) {n : ℕ} (hl : a.card ≤ n) (hu : n ≤ b.card) :
    ∃ r : Finset ι, a ⊆ r ∧ r ⊆ b ∧ r.card = n := by
  classical
  have hc := Finset.card_sdiff_add_card_eq_card hab
  obtain ⟨t, ht, he⟩ := Finset.exists_subset_card_eq (s := b \ a) (n := n - a.card) (by omega)
  refine ⟨a ∪ t, Finset.subset_union_left, Finset.union_subset hab
    (ht.trans Finset.sdiff_subset), ?_⟩
  have hd : Disjoint a t := Finset.disjoint_left.mpr fun _ hi hj ↦
    (Finset.mem_sdiff.mp (ht hj)).2 hi
  rw [Finset.card_union_of_disjoint hd, he]
  omega

/-- The identified set of headcounts has no integer gaps. Observations are
the pair of reported band schedules, and the latent schedule is actual income. -/
theorem sharp (h : ∀ i ∈ s, l i ≤ u i) (z : K) :
    identifiedSet {m : ((ι → K) × (ι → K)) × (ι → K) |
      ∀ i ∈ s, m.1.1 i ≤ m.2 i ∧ m.2 i ≤ m.1.2 i}
      Prod.fst (fun m ↦ (s.filter fun i ↦ m.2 i < z).card) (l, u) =
      {n | (s.filter fun i ↦ u i < z).card ≤ n ∧ n ≤ (s.filter fun i ↦ l i < z).card} := by
  ext n
  rw [mem_identifiedSet]
  constructor
  · rintro ⟨⟨⟨a, b⟩, y⟩, hm, he, rfl⟩
    change (a, b) = (l, u) at he
    cases he
    obtain ⟨ha, hb⟩ := sandwich hm z
    exact ⟨Finset.card_le_card ha, Finset.card_le_card hb⟩
  · rintro ⟨hl, hu⟩
    have hab := (sandwich (s := s) (l := l) (y := l) (u := u)
      (fun i hi ↦ ⟨le_rfl, h i hi⟩) z).1
    obtain ⟨r, ha, hb, he⟩ := roster hab hl hu
    obtain ⟨y, hy, hr⟩ := realize h ha hb
    exact ⟨((l, u), y), hy, rfl, (congrArg Finset.card hr).trans he⟩

end MathEconLib.Identification.Poverty
