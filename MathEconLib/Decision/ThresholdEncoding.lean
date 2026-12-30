/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Pi

/-!
# Exact discretization of observed threshold encoders

For a finite nonempty population, a weak threshold produces only one distinct binary
encoder per observed score, together with the all-low encoder. Replacing a real threshold
by its next observed score (or a strict upper sentinel) preserves every observed message.
The ordered two-cutoff variant retains a distinct abstention or unknown message.

## Historical motivation

Yu. I. Zhuravlev and A. F. Mukhamedgaliev (1976), *The coding of information that is
optimal with respect to the accuracy of the prediction*, Zh. Vychisl. Mat. Mat. Fiz.
16(6), 1551–1558; English translation 16(6), 166–173.
https://www.mathnet.ru/eng/zvmmf6057
https://doi.org/10.1016/0041-5553(76)90051-3

Sections 1–2 of the original Russian paper motivate joint optimization of coding
and downstream classification, including an unknown code for ambiguous observations.
The finite threshold-snap/cardinality statements here are a separate modern adaptation,
not a translation or claim that the 1976 paper proved these exact statements.
The reduction applies only to objectives and constraints that depend on the generated
encoder, not the raw thresholds, and it implies no out-of-sample guarantee.

MEL #1979 already optimizes unrestricted deterministic encoders. The present module
restricts a continuous threshold family to an exact finite family of encoder traces,
without importing or duplicating that example's rescue-policy optimization.
-/

@[expose] public noncomputable section

open Finset
namespace MathEconLib.Decision.ThresholdEncoding

variable {S : Type*} [Fintype S] [Nonempty S] (f : S → ℝ)

/-- The distinct observed real scores, counting ties only once. -/
def scores : Finset ℝ := univ.image f

theorem scores_nonempty : (scores f).Nonempty := univ_nonempty.image f

omit [Nonempty S] in
theorem score_mem (s : S) : f s ∈ scores f :=
  mem_image.mpr ⟨s, mem_univ _, rfl⟩

/-- A canonical cutoff strictly above every observed score. -/
def upperCut : ℝ := (scores f).max' (scores_nonempty f) + 1

theorem lt_upperCut {x : ℝ} (hx : x ∈ scores f) : x < upperCut f :=
  (le_max' _ _ hx).trans_lt (lt_add_of_pos_right _ zero_lt_one)

theorem upperCut_notMem : upperCut f ∉ scores f :=
  fun h ↦ (lt_irrefl _ (lt_upperCut f h))

/-- Every observed score and one upper sentinel. -/
def representatives : Finset ℝ := insert (upperCut f) (scores f)

theorem representatives_nonempty : (representatives f).Nonempty := by
  exact insert_nonempty _ _

theorem representatives_card : (representatives f).card = (scores f).card + 1 :=
  card_insert_of_notMem (upperCut_notMem f)

private theorem rep_le_upperCut {x : ℝ} (hx : x ∈ representatives f) : x ≤ upperCut f := by
  rcases mem_insert.mp hx with rfl | hx'
  · exact le_rfl
  · exact (lt_upperCut f hx').le

/-- Observed scores at or above the requested weak cutoff. -/
def candidates (t : ℝ) : Finset ℝ := (scores f).filter fun x ↦ t ≤ x

/-- Next observed score, or the upper sentinel when no observed score qualifies. -/
def snap (t : ℝ) : ℝ :=
  if h : (candidates f t).Nonempty then (candidates f t).min' h else upperCut f

theorem snap_mem (t : ℝ) : snap f t ∈ representatives f := by
  unfold snap
  split_ifs with h
  · exact mem_insert_of_mem ((mem_filter.mp (min'_mem _ _)).1)
  · exact mem_insert_self _ _

/-- The weak comparison agrees at every observed state, including ties. -/
theorem snap_le_score_iff (t : ℝ) (s : S) : snap f t ≤ f s ↔ t ≤ f s := by
  by_cases h : (candidates f t).Nonempty
  · rw [snap, dite_eq_left h]
    constructor
    · intro hs
      have hm : (candidates f t).min' h ∈ candidates f t := min'_mem _ _
      have ht : t ≤ (candidates f t).min' h := (mem_filter.mp hm).2
      exact ht.trans hs
    · intro hs
      exact min'_le _ _ (mem_filter.mpr ⟨score_mem f s, hs⟩)
  · rw [snap, dite_eq_right h]
    constructor
    · intro hs
      exact ((not_le_of_gt (lt_upperCut f (score_mem f s))) hs).elim
    · intro hs
      exact (h ⟨f s, mem_filter.mpr ⟨score_mem f s, hs⟩⟩).elim

/-- Snapping cannot reverse the order of two cutoffs. -/
theorem snap_mono : Monotone (snap f) := by
  intro a b hab
  by_cases hb : (candidates f b).Nonempty
  · have hm := mem_filter.mp (min'_mem (candidates f b) hb)
    have hma : (candidates f b).min' hb ∈ candidates f a :=
      mem_filter.mpr ⟨hm.1, hab.trans hm.2⟩
    have ha : (candidates f a).Nonempty := ⟨_, hma⟩
    rw [snap, dite_eq_left ha, snap, dite_eq_left hb]
    exact min'_le _ _ hma
  · have he : snap f b = upperCut f := dite_eq_right hb
    rw [he]
    exact rep_le_upperCut f (snap_mem f a)

/-- True at or above the cutoff; false below it. -/
def binaryEncoder (t : ℝ) (s : S) : Bool := decide (t ≤ f s)

theorem binary_snap (t : ℝ) : binaryEncoder f (snap f t) = binaryEncoder f t := by
  funext s
  simp only [binaryEncoder, snap_le_score_iff]

private theorem binary_ne_of_lt {a b : ℝ} (ha : a ∈ representatives f)
    (hb : b ∈ representatives f) (hlt : a < b) :
    binaryEncoder f a ≠ binaryEncoder f b := by
  have ha' : a ∈ scores f := by
    rcases mem_insert.mp ha with rfl | h
    · exact ((not_lt_of_ge (rep_le_upperCut f hb)) hlt).elim
    · exact h
  obtain ⟨s, _, hs⟩ := mem_image.mp ha'
  intro he
  have ht := congrFun he s
  simp [binaryEncoder, hs, not_le_of_gt hlt] at ht

/-- Distinct representatives induce distinct observed binary encoders. -/
theorem binary_injOn : Set.InjOn (binaryEncoder f) (representatives f : Set ℝ) := by
  intro a ha b hb h
  rcases lt_trichotomy a b with hlt | he | hgt
  · exact (binary_ne_of_lt f ha hb hlt h).elim
  · exact he
  · exact (binary_ne_of_lt f hb ha hgt h.symm).elim

/-- The finite set of all binary encoders induced by real cutoffs. -/
def binaryEncoders : Finset (S → Bool) := by
  classical
  exact (representatives f).image (binaryEncoder f)

/-- Every real cutoff belongs to the finite encoder image, and every item has a real cutoff. -/
theorem binaryEncoders_exact (e : S → Bool) :
    e ∈ binaryEncoders f ↔ ∃ t : ℝ, binaryEncoder f t = e := by
  classical
  unfold binaryEncoders
  constructor
  · rintro h
    obtain ⟨t, _, ht⟩ := mem_image.mp h
    exact ⟨t, ht⟩
  · rintro ⟨t, rfl⟩
    exact mem_image.mpr ⟨snap f t, snap_mem f t, binary_snap f t⟩

/-- There are exactly one plus the number of distinct observed scores binary threshold encoders. -/
theorem binaryEncoders_card : (binaryEncoders f).card = (scores f).card + 1 := by
  classical
  rw [binaryEncoders, card_image_of_injOn (binary_injOn f), representatives_card]

/-- Feasibility of arbitrary encoder-dependent downstream choices is unchanged by the finite
threshold reduction. The predicate can itself quantify over continuous posted terms. -/
theorem exists_binary_iff (P : (S → Bool) → Prop) :
    (∃ t : ℝ, P (binaryEncoder f t)) ↔
      ∃ r ∈ representatives f, P (binaryEncoder f r) := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨snap f t, snap_mem f t, ?_⟩
    simpa only [binary_snap] using ht
  · rintro ⟨t, _, ht⟩
    exact ⟨t, ht⟩

/-- None is the unknown middle message; false is below the lower cutoff; true is at or
above the upper cutoff. When the cutoffs coincide, the middle is empty. -/
def ternaryEncoder (a b : ℝ) (s : S) : Option Bool :=
  if b ≤ f s then some true else if a ≤ f s then none else some false

theorem ternary_snap (a b : ℝ) :
    ternaryEncoder f (snap f a) (snap f b) = ternaryEncoder f a b := by
  funext s
  simp only [ternaryEncoder, snap_le_score_iff]

/-- Strictly ordered pairs of representatives plus their diagonal (coincident cutoffs). -/
def orderedPairs : Finset (ℝ × ℝ) :=
  ((representatives f ×ˢ representatives f).filter fun p ↦ p.1 < p.2) ∪
    (representatives f).diag

theorem mem_orderedPairs (a b : ℝ) :
    (a, b) ∈ orderedPairs f ↔ a ∈ representatives f ∧ b ∈ representatives f ∧ a ≤ b := by
  simp only [orderedPairs, mem_union, mem_filter, mem_product, mem_diag]
  constructor
  · rintro (⟨⟨ha, hb⟩, hlt⟩ | ⟨ha, rfl⟩)
    · exact ⟨ha, hb, hlt.le⟩
    · exact ⟨ha, ha, le_rfl⟩
  · rintro ⟨ha, hb, hab⟩
    rcases hab.lt_or_eq with hlt | rfl
    · exact Or.inl ⟨⟨ha, hb⟩, hlt⟩
    · exact Or.inr ⟨ha, rfl⟩

/-- The ordered representative domain has the triangular number of pairs.
For k observed scores the expression is choose(k+1,2)+(k+1) = (k+1)(k+2)/2. -/
theorem orderedPairs_card :
    (orderedPairs f).card = ((scores f).card + 1).choose 2 + ((scores f).card + 1) := by
  classical
  have hd : Disjoint ((representatives f ×ˢ representatives f).filter fun p ↦ p.1 < p.2)
      (representatives f).diag := by
    rw [disjoint_left]
    intro p hp hq
    exact (mem_filter.mp hp).2.ne (mem_diag.mp hq).2
  rw [orderedPairs, card_union_of_disjoint hd, card_product_filter_lt, diag_card,
    representatives_card]

/-- Finite ternary encoder traces, indexed only by ordered cutoff representatives. -/
def ternaryEncoders : Finset (S → Option Bool) := by
  classical
  exact (orderedPairs f).image fun p ↦ ternaryEncoder f p.1 p.2

theorem ternaryEncoders_card_le :
    (ternaryEncoders f).card ≤ ((scores f).card + 1).choose 2 + ((scores f).card + 1) := by
  classical
  unfold ternaryEncoders
  exact card_image_le.trans_eq (orderedPairs_card f)

/-- Encoder-dependent feasibility with two ordered cutoffs reduces exactly to finite pairs. -/
theorem exists_ternary_iff (P : (S → Option Bool) → Prop) :
    (∃ a b : ℝ, a ≤ b ∧ P (ternaryEncoder f a b)) ↔
      ∃ p ∈ orderedPairs f, P (ternaryEncoder f p.1 p.2) := by
  constructor
  · rintro ⟨a, b, hab, hP⟩
    refine ⟨(snap f a, snap f b), (mem_orderedPairs f _ _).mpr
      ⟨snap_mem f a, snap_mem f b, snap_mono f hab⟩, ?_⟩
    rwa [ternary_snap]
  · rintro ⟨⟨a, b⟩, hp, hP⟩
    exact ⟨a, b, ((mem_orderedPairs f a b).mp hp).2.2, hP⟩

end MathEconLib.Decision.ThresholdEncoding
