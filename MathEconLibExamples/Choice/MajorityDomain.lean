/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Preferences.Profile
import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases

/-!
# Majority triangles on restricted ordinal preference domains

A pairwise comparison is accepted only when strictly more than half of all
voters strictly prefer the second alternative. With no ties on a pair, this
agrees with comparing the two opposing supporter counts. Any strict majority triangle
forces voters realizing all three cyclic preference patterns on that triple:
two majority-supporter sets must intersect, and each intersection witnesses
one pattern. Conversely the three cyclic rankings supply a three-voter
majority triangle. Three voters are necessary.

This is a strict three-cycle criterion, not a claim of transitivity or
acyclicity for incomplete majority relations with ties. For strict rankings
and an odd electorate, the majority relation on distinct alternatives is a
tournament, where absence of triangles does imply transitivity. Since the
criterion quantifies over ordered triples, both cyclic orientations are
included. No cardinal utility or interpersonal comparisons are required.

Classical background: J.-A.-N. de Caritat, Marquis de Condorcet (1785),
*Essai sur l'application de l'analyse à la probabilité des décisions
rendues à la pluralité des voix*; K. J. Arrow (1963), *Social Choice and
Individual Values*, 2nd ed. This is a finite domain criterion and example,
not a new Arrow impossibility theorem. Uses Ritik Jain's native
preference profile API, without adding a general voting-rule carrier.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.Choice.MajorityDomain

open MathEconLib.Preferences

variable {X N : Type*}

/-- Voters who strictly prefer the second alternative over the first. -/
def supporters [Fintype N] (P : Profile N (fun _ => X)) (a b : X) : Finset N := by
  classical
  exact Finset.univ.filter (fun i => (P i).toPreference.lt a b)

/-- Absolute strict majority of all voters; abstentions or ties do not count. -/
def strictMajority [Fintype N] (P : Profile N (fun _ => X)) (a b : X) : Prop :=
  Fintype.card N < 2 * (supporters P a b).card

/-- The oriented triangle with comparisons from lower to higher alternatives. -/
def strictTriangle [Fintype N] (P : Profile N (fun _ => X)) (a b c : X) : Prop :=
  strictMajority P a b ∧ strictMajority P b c ∧ strictMajority P c a

/-- The domain supplies one ranking for each of the three cyclic patterns. -/
def cyclicPatterns (D : Set (CompletePreference X)) (a b c : X) : Prop :=
  (∃ p ∈ D, p.toPreference.lt a b ∧ p.toPreference.lt b c) ∧
  (∃ p ∈ D, p.toPreference.lt b c ∧ p.toPreference.lt c a) ∧
  (∃ p ∈ D, p.toPreference.lt c a ∧ p.toPreference.lt a b)

@[simp]
theorem mem_supporters [Fintype N] (P : Profile N (fun _ => X)) (i : N) (a b : X) :
    i ∈ supporters P a b ↔ (P i).toPreference.lt a b := by
  classical
  simp [supporters]

/-- On a pair with no individual ties, absolute majority agrees with
strict comparison of the two opposing supporter counts. This is the
interface to the ordinary majority of linear rankings. -/
theorem strictMajority_iff_supporter_card_gt [Fintype N]
    (P : Profile N (fun _ => X)) {a b : X}
    (h : ∀ i, (P i).toPreference.lt a b ∨ (P i).toPreference.lt b a) :
    strictMajority P a b ↔ (supporters P b a).card < (supporters P a b).card := by
  classical
  have hd : Disjoint (supporters P a b) (supporters P b a) := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hj
    exact (P i).toPreference.lt_asymm ((mem_supporters P i a b).mp hi)
      ((mem_supporters P i b a).mp hj)
  have hu : supporters P a b ∪ supporters P b a = Finset.univ := by
    ext i
    simp only [Finset.mem_union, mem_supporters, Finset.mem_univ, iff_true]
    exact h i
  have hc := Finset.card_union_of_disjoint hd
  rw [hu, Finset.card_univ] at hc
  unfold strictMajority
  omega

/-- Two absolute strict majorities necessarily have a common voter. -/
theorem common_supporter [Fintype N] (P : Profile N (fun _ => X)) {a b c d : X}
    (hab : strictMajority P a b) (hcd : strictMajority P c d) :
    ∃ i, (P i).toPreference.lt a b ∧ (P i).toPreference.lt c d := by
  classical
  by_contra h
  have hd : Disjoint (supporters P a b) (supporters P c d) := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hj
    exact h ⟨i, (mem_supporters P i a b).mp hi, (mem_supporters P i c d).mp hj⟩
  have hc : (supporters P a b).card + (supporters P c d).card ≤ Fintype.card N := by
    rw [← Finset.card_union_of_disjoint hd]
    simpa using Finset.card_le_card
      (Finset.subset_univ (supporters P a b ∪ supporters P c d))
  unfold strictMajority at hab hcd
  omega

/-- A majority triangle forces all three cyclic rankings inside the domain. -/
theorem cyclicPatterns_of_triangle [Fintype N] (D : Set (CompletePreference X))
    (P : Profile N (fun _ => X)) (hP : ∀ i, P i ∈ D) {a b c : X}
    (h : strictTriangle P a b c) : cyclicPatterns D a b c := by
  obtain ⟨i, hi, hi'⟩ := common_supporter P h.1 h.2.1
  obtain ⟨j, hj, hj'⟩ := common_supporter P h.2.1 h.2.2
  obtain ⟨k, hk, hk'⟩ := common_supporter P h.2.2 h.1
  exact ⟨⟨P i, hP i, hi, hi'⟩, ⟨P j, hP j, hj, hj'⟩, ⟨P k, hP k, hk, hk'⟩⟩

private theorem voter_no_triangle (p : CompletePreference X) {a b c : X}
    (hab : p.toPreference.lt a b) (hbc : p.toPreference.lt b c)
    (hca : p.toPreference.lt c a) : False :=
  p.toPreference.lt_asymm (p.toPreference.lt_trans hab hbc) hca

/-- Every strict majority triangle needs at least three distinct voters.
The three pairwise intersections cannot share a voter in a transitive preference. -/
theorem three_le_card_of_triangle [Fintype N] (P : Profile N (fun _ => X)) {a b c : X}
    (h : strictTriangle P a b c) : 3 ≤ Fintype.card N := by
  classical
  obtain ⟨i, hi, hi'⟩ := common_supporter P h.1 h.2.1
  obtain ⟨j, hj, hj'⟩ := common_supporter P h.2.1 h.2.2
  obtain ⟨k, hk, hk'⟩ := common_supporter P h.2.2 h.1
  have hij : i ≠ j := by
    intro e
    subst j
    exact voter_no_triangle (P i) hi hi' hj'
  have hik : i ≠ k := by
    intro e
    subst k
    exact voter_no_triangle (P i) hi hi' hk
  have hjk : j ≠ k := by
    intro e
    subst k
    exact voter_no_triangle (P j) hk' hj hj'
  have hc := Finset.card_le_card (Finset.subset_univ ({i, j, k} : Finset N))
  simpa [hij, hik, hjk] using hc

private theorem majority_of_two (P : Profile (Fin 3) (fun _ => X))
    {i j : Fin 3} (hne : i ≠ j) {a b : X}
    (hi : (P i).toPreference.lt a b) (hj : (P j).toPreference.lt a b) :
    strictMajority P a b := by
  classical
  have hsub : ({i, j} : Finset (Fin 3)) ⊆ supporters P a b := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with hk | hk
    · subst k
      exact (mem_supporters P i a b).mpr hi
    · subst k
      exact (mem_supporters P j a b).mpr hj
  have hc := Finset.card_le_card hsub
  simp [hne] at hc
  unfold strictMajority
  rw [Fintype.card_fin]
  omega

/-- The three cyclic patterns are sufficient: select one voter of each.
All six required comparisons are over the native preference profiles. -/
theorem exists_three_vote_triangle (D : Set (CompletePreference X)) {a b c : X}
    (h : cyclicPatterns D a b c) :
    ∃ P : Profile (Fin 3) (fun _ => X), (∀ i, P i ∈ D) ∧ strictTriangle P a b c := by
  rcases h with ⟨⟨p, hp, hab, hbc⟩, ⟨q, hq, qbc, qca⟩, ⟨r, hr, rca, rab⟩⟩
  let P : Profile (Fin 3) (fun _ => X) :=
    fun i => if i = 0 then p else if i = 1 then q else r
  have ha0 : P 0 = p := by simp [P]
  have ha1 : P 1 = q := by simp [P]
  have ha2 : P 2 = r := by simp [P]
  refine ⟨P, ?_, ?_⟩
  · intro i
    fin_cases i
    · change P 0 ∈ D
      simpa only [ha0] using hp
    · change P 1 ∈ D
      simpa only [ha1] using hq
    · change P 2 ∈ D
      simpa only [ha2] using hr
  · refine ⟨?_, ?_, ?_⟩
    · apply majority_of_two P (i := 0) (j := 2) (by decide)
      · simpa only [ha0] using hab
      · simpa only [ha2] using rab
    · apply majority_of_two P (i := 0) (j := 1) (by decide)
      · simpa only [ha0] using hbc
      · simpa only [ha1] using qbc
    · apply majority_of_two P (i := 1) (j := 2) (by decide)
      · simpa only [ha1] using qca
      · simpa only [ha2] using rca

/-- Exact domain characterization: all finite electorates avoid strict majority
triangles iff every ordered triple lacks at least one of its cyclic patterns. -/
theorem no_majority_triangles_iff (D : Set (CompletePreference X)) :
    (∀ (n : ℕ) (P : Profile (Fin n) (fun _ => X)), (∀ i, P i ∈ D) →
      ∀ a b c, ¬strictTriangle P a b c) ↔
      ∀ a b c, ¬cyclicPatterns D a b c := by
  constructor
  · intro h a b c hc
    obtain ⟨P, hp, ht⟩ := exists_three_vote_triangle D hc
    exact h 3 P hp a b c ht
  · intro h n P hp a b c ht
    exact h a b c (cyclicPatterns_of_triangle D P hp ht)

/-- Three cyclic strict rankings on three alternatives, encoded by ranks.
The rank is only an order representation, not interpersonal utility. -/
def rank (i x : Fin 3) : ℕ := (x.val + 3 - i.val) % 3

/-- A genuine minimal three-voter example on the unrestricted domain. -/
theorem concrete_three_voter_triangle :
    ∃ P : Profile (Fin 3) (fun _ => Fin 3), strictTriangle P 0 1 2 := by
  have h : cyclicPatterns (Set.univ : Set (CompletePreference (Fin 3))) 0 1 2 := by
    refine ⟨⟨CompletePreference.ofUtility (rank 0), Set.mem_univ _, ?_, ?_⟩,
      ⟨CompletePreference.ofUtility (rank 1), Set.mem_univ _, ?_, ?_⟩,
      ⟨CompletePreference.ofUtility (rank 2), Set.mem_univ _, ?_, ?_⟩⟩
    all_goals
      rw [CompletePreference.toPreference_ofUtility, Preference.ofUtility_lt_iff]
      decide
  obtain ⟨P, _, hp⟩ := exists_three_vote_triangle Set.univ h
  exact ⟨P, hp⟩

/-- Strict majority cannot point in both directions, even with tied ballots. -/
theorem strictMajority_asymm [Fintype N] (P : Profile N (fun _ => X)) {a b : X}
    (hab : strictMajority P a b) : ¬strictMajority P b a := by
  intro hba
  obtain ⟨i, hi, hj⟩ := common_supporter P hab hba
  exact (P i).toPreference.lt_asymm hi hj

/-- On a pair with no individual ties, an odd electorate picks one direction. -/
theorem strictMajority_total_of_odd [Fintype N] (P : Profile N (fun _ => X))
    (hodd : Fintype.card N % 2 = 1) {a b : X}
    (h : ∀ i, (P i).toPreference.lt a b ∨ (P i).toPreference.lt b a) :
    strictMajority P a b ∨ strictMajority P b a := by
  classical
  have hd : Disjoint (supporters P a b) (supporters P b a) := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hj
    exact (P i).toPreference.lt_asymm ((mem_supporters P i a b).mp hi)
      ((mem_supporters P i b a).mp hj)
  have hu : supporters P a b ∪ supporters P b a = Finset.univ := by
    ext i
    simp only [Finset.mem_union, mem_supporters, Finset.mem_univ, iff_true]
    exact h i
  have hc := Finset.card_union_of_disjoint hd
  rw [hu, Finset.card_univ] at hc
  unfold strictMajority
  omega

/-- A strict-profile odd electorate on a domain excluding cyclic patterns
has a transitive strict majority relation. No tie-breaking or cardinal
utility assumption enters the result. -/
theorem strictMajority_transitive_of_domain_odd [Fintype N]
    (D : Set (CompletePreference X)) (P : Profile N (fun _ => X))
    (hP : ∀ i, P i ∈ D) (hD : ∀ a b c, ¬cyclicPatterns D a b c)
    (hodd : Fintype.card N % 2 = 1)
    (hstrict : ∀ i (a b : X), a ≠ b →
      (P i).toPreference.lt a b ∨ (P i).toPreference.lt b a) :
    ∀ ⦃a b c : X⦄, strictMajority P a b → strictMajority P b c → strictMajority P a c := by
  intro a b c hab hbc
  by_cases hac : a = c
  · subst c
    exact False.elim (strictMajority_asymm P hab hbc)
  rcases strictMajority_total_of_odd P hodd (fun i => hstrict i a c hac) with h | h
  · exact h
  · exact False.elim (hD a b c (cyclicPatterns_of_triangle D P hP ⟨hab, hbc, h⟩))

/-- Add one voter while retaining every original voter and preference. -/
def addBallot (P : Profile N (fun _ => X)) (p : CompletePreference X) :
    Profile (Option N) (fun _ => X)
  | none => p
  | some i => P i

/-- For an even electorate all existing strict majority comparisons survive
addition of any one ballot. This is persistence of strict edges, not a
claim that the original even majority relation is transitive. -/
theorem strictMajority_addBallot_of_even [Fintype N]
    (P : Profile N (fun _ => X)) (p : CompletePreference X)
    (heven : Fintype.card N % 2 = 0) {a b : X} (hab : strictMajority P a b) :
    strictMajority (addBallot P p) a b := by
  classical
  let e : N ↪ Option N := ⟨Option.some, fun _ _ h => Option.some.inj h⟩
  have hs : (supporters P a b).map e ⊆ supporters (addBallot P p) a b := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    apply (mem_supporters (addBallot P p) (e i) a b).mpr
    exact (mem_supporters P i a b).mp hi
  have hc := Finset.card_le_card hs
  rw [Finset.card_map] at hc
  unfold strictMajority at hab ⊢
  rw [Fintype.card_option]
  omega

private theorem no_majority_cycle_of_transitive [Fintype N]
    (P : Profile N (fun _ => X))
    (ht : ∀ ⦃a b c : X⦄, strictMajority P a b → strictMajority P b c → strictMajority P a c)
    (a : X) :
    ¬Relation.TransGen (strictMajority P) a a := by
  let _ : IsTrans X (strictMajority P) := ⟨fun _ _ _ h₁ h₂ => ht h₁ h₂⟩
  intro h
  rw [Relation.transGen_eq_self] at h
  exact strictMajority_asymm P h h

/-- Every finite electorate on a nonempty domain of strict linear rankings
excluding the cyclic patterns is acyclic, including even electorates.
For even electorates, add a domain ballot and use the transitive odd
majority relation; any directed cycle of the original strict edges
would survive. The original even relation need not be transitive. -/
theorem no_majority_cycles_of_strict_domain [Fintype N]
    (D : Set (CompletePreference X)) (P : Profile N (fun _ => X))
    (hne : D.Nonempty) (hP : ∀ i, P i ∈ D)
    (hD : ∀ a b c, ¬cyclicPatterns D a b c)
    (hstrict : ∀ p ∈ D, ∀ (a b : X), a ≠ b →
      p.toPreference.lt a b ∨ p.toPreference.lt b a) (a : X) :
    ¬Relation.TransGen (strictMajority P) a a := by
  by_cases hodd : Fintype.card N % 2 = 1
  · exact no_majority_cycle_of_transitive P
      (strictMajority_transitive_of_domain_odd D P hP hD hodd
        (fun i => hstrict (P i) (hP i))) a
  · have heven : Fintype.card N % 2 = 0 := by omega
    obtain ⟨p, hp⟩ := hne
    let Q := addBallot P p
    have hQ : ∀ i, Q i ∈ D := by
      intro i
      cases i with
      | none => exact hp
      | some j => exact hP j
    have hoddQ : Fintype.card (Option N) % 2 = 1 := by
      rw [Fintype.card_option]
      omega
    have ht := strictMajority_transitive_of_domain_odd D Q hQ hD hoddQ
      (fun i => hstrict (Q i) (hQ i))
    intro hc
    have hh : strictMajority P ≤ strictMajority Q :=
      fun _ _ hab => strictMajority_addBallot_of_even P p heven hab
    exact no_majority_cycle_of_transitive Q ht a (Relation.TransGen.mono hh a a hc)

/-- Exact acyclicity criterion across all finite electorates of a nonempty
strict-ranking domain. The three-voter construction supplies necessity;
odd completion of an even electorate supplies sufficiency. -/
theorem no_majority_cycles_iff_strict_domain (D : Set (CompletePreference X))
    (hne : D.Nonempty)
    (hstrict : ∀ p ∈ D, ∀ (a b : X), a ≠ b →
      p.toPreference.lt a b ∨ p.toPreference.lt b a) :
    (∀ (n : ℕ) (P : Profile (Fin n) (fun _ => X)), (∀ i, P i ∈ D) →
      ∀ a, ¬Relation.TransGen (strictMajority P) a a) ↔
      ∀ a b c, ¬cyclicPatterns D a b c := by
  constructor
  · intro h a b c hc
    obtain ⟨P, hp, ht⟩ := exists_three_vote_triangle D hc
    exact h 3 P hp a (.tail (.tail (.single ht.1) ht.2.1) ht.2.2)
  · intro h n P hp a
    exact no_majority_cycles_of_strict_domain D P hne hp h hstrict a

end MathEconLibExamples.Choice.MajorityDomain
