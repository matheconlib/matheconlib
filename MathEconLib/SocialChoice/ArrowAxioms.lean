/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.SocialChoice.ArrowPolarity
public import MathEconLib.Choice.Maximizers

/-!
# Pairwise positive association and choice independence

Pairwise nonimposition and global positive association, together with IIA, imply Pareto
on a domain permitting each alternative to be moved to the unique top. This gives Arrow's
conclusion both on linear profiles and on all complete preference profiles. The global
raising condition preserves all other comparisons and all weak and strict advantages of
the raised alternative.

A stronger pairwise positive-association condition implies IIA itself and gives a second
version with no separate IIA premise. These are modern monotonicity formulations; no
equivalence with the precise axioms of Arrow's 1951 edition is asserted.

IIA also has a choice formulation: agreement of individual maximizer sets on a two-element
menu implies agreement of the social maximizer sets on that menu. This is an ordinal choice
condition; it does not assume a cardinal utilitarian objective.
-/

@[expose] public section

namespace MathEconLib.SocialChoice

open MathEconLib.Preferences

universe u v

variable {N : Type u} {X : Type v} {D : Set (Profile N fun _ => X)}
  {F : SocialWelfareFunction D}

/-- Modern pairwise positive association: preserving each agent's weak and strict support
for `y` against `x` preserves society's strict preference for `y` against `x`. -/
def IsPairwisePositiveAssociation (F : SocialWelfareFunction D) : Prop :=
  ∀ (P Q : {P // P ∈ D}) (x y : X),
    (∀ i, x ≼[P.1 i] y → x ≼[Q.1 i] y) →
    (∀ i, x ≺[P.1 i] y → x ≺[Q.1 i] y) →
    x ≺[F P] y → x ≺[F Q] y

/-- Pairwise positive association already implies IIA for complete social preferences. -/
theorem IsPairwisePositiveAssociation.isIIA (hMon : IsPairwisePositiveAssociation F) :
    IsIIA F := by
  intro P Q x y h
  have transfer : x ≺[F P] y ↔ x ≺[F Q] y := by
    constructor
    · exact hMon P Q x y (fun i => (h i).2.mp)
        (fun i hi => ⟨(h i).2.mp hi.1, fun hr => hi.2 ((h i).1.mpr hr)⟩)
    · exact hMon Q P x y (fun i => (h i).2.mpr)
        (fun i hi => ⟨(h i).2.mpr hi.1, fun hr => hi.2 ((h i).1.mp hr)⟩)
  rw [← (F P).not_lt, ← (F Q).not_lt]
  exact not_congr transfer

/-- With two distinct alternatives, nonimposition and pairwise positive association force
the electorate to be nonempty. -/
theorem nonempty_of_pairwise_nonimposition_of_positiveAssociation
    {a b : X} (hab : a ≠ b)
    (hOnto : IsPairwiseNonimposed F)
    (hMon : IsPairwisePositiveAssociation F) : Nonempty N := by
  classical
  by_contra hN
  have : IsEmpty N := ⟨fun i => hN ⟨i⟩⟩
  obtain ⟨P, hP⟩ := hOnto a b hab
  obtain ⟨Q, hQ⟩ := hOnto b a hab.symm
  exact (F Q).lt_asymm (hMon P Q a b (fun i => isEmptyElim i)
    (fun i => isEmptyElim i) hP) hQ

/-- Pairwise nonimposition and pairwise positive association imply unanimous strict
preference preservation on any domain, for a nonempty electorate. -/
theorem isPareto_of_pairwise_nonimposition_of_positiveAssociation [Nonempty N]
    (hOnto : IsPairwiseNonimposed F)
    (hMon : IsPairwisePositiveAssociation F) : IsPareto F := by
  intro Q x y hQ
  have hxy : y ≠ x := by
    rintro rfl
    obtain ⟨i⟩ := ‹Nonempty N›
    exact (Q.1 i).toPreference.lt_irrefl y (hQ i)
  obtain ⟨P, hP⟩ := hOnto y x hxy
  exact hMon P Q y x (fun i _ => (hQ i).1) (fun i _ => hQ i) hP

/-- Pairwise nonimposition and pairwise positive association give Arrow's conclusion.
Independence follows from the latter assumption. -/
theorem isDictatorial_of_nonimposition_of_pairwisePositiveAssociation
    [Finite N] [TripleRich D] {a b c : X} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hOnto : IsPairwiseNonimposed F) (hMon : IsPairwisePositiveAssociation F) :
    IsDictatorial F := by
  have := nonempty_of_pairwise_nonimposition_of_positiveAssociation hab hOnto hMon
  exact TripleRich.isDictatorial hab hac hbc
    (isPareto_of_pairwise_nonimposition_of_positiveAssociation hOnto hMon) hMon.isIIA

/-- Raising `x` preserves its weak and strict advantages and leaves every comparison
between alternatives other than `x` unchanged. -/
def RaisesAlternative (P Q : Profile N fun _ => X) (x : X) : Prop :=
  (∀ i y, y ≼[P i] x → y ≼[Q i] x) ∧
  (∀ i y, y ≺[P i] x → y ≺[Q i] x) ∧
  (∀ i y z, y ≠ x → z ≠ x → (y ≼[P i] z ↔ y ≼[Q i] z))

/-- Every alternative can be raised to the unique top while remaining in the domain. -/
class TopRaisingRich (D : Set (Profile N fun _ => X)) : Prop where
  /-- Realize a raising operation with the specified alternative strictly above all others. -/
  raise : ∀ (P : {P // P ∈ D}) x, ∃ Q : {P // P ∈ D},
    RaisesAlternative P.1 Q.1 x ∧ ∀ i y, y ≠ x → y ≺[Q.1 i] x

/-- Modern global positive association: raising one alternative preserves its social
strict advantages. This definition permits a change with no strict individual improvement. -/
def IsPositiveAssociation (F : SocialWelfareFunction D) : Prop :=
  ∀ (P Q : {P // P ∈ D}) (x : X), RaisesAlternative P.1 Q.1 x →
    ∀ y, y ≺[F P] x → y ≺[F Q] x

/-- Pairwise positive association implies the global raising condition. -/
theorem IsPairwisePositiveAssociation.isPositiveAssociation
    (hMon : IsPairwisePositiveAssociation F) : IsPositiveAssociation F :=
  fun P Q x h y => hMon P Q y x (fun i => h.1 i y) (fun i => h.2.1 i y)

/-- Nonimposition and global positive association force a nonempty electorate as soon as
there are two distinct alternatives. -/
theorem nonempty_of_nonimposition_of_positiveAssociation {a b : X} (hab : a ≠ b)
    (hOnto : IsPairwiseNonimposed F)
    (hMon : IsPositiveAssociation F) : Nonempty N := by
  classical
  by_contra hN
  have : IsEmpty N := ⟨fun i => hN ⟨i⟩⟩
  obtain ⟨P, hP⟩ := hOnto a b hab
  obtain ⟨Q, hQ⟩ := hOnto b a hab.symm
  have hRaise : RaisesAlternative P.1 Q.1 b :=
    ⟨fun i => isEmptyElim i, fun i => isEmptyElim i, fun i => isEmptyElim i⟩
  exact (F Q).lt_asymm (hMon P Q b hRaise a hP) hQ

/-- On a domain allowing any alternative to be raised to the unique top, nonimposition,
global positive association, and IIA imply Pareto. -/
theorem isPareto_of_nonimposition_of_positiveAssociation_of_isIIA [Nonempty N]
    (hTop : ∀ (P : {P // P ∈ D}) x, ∃ Q : {P // P ∈ D},
      RaisesAlternative P.1 Q.1 x ∧ ∀ i y, y ≠ x → y ≺[Q.1 i] x)
    (hOnto : IsPairwiseNonimposed F)
    (hMon : IsPositiveAssociation F) (hIIA : IsIIA F) : IsPareto F := by
  intro T x y hT
  have hyx : y ≠ x := by
    rintro rfl
    obtain ⟨i⟩ := ‹Nonempty N›
    exact (T.1 i).toPreference.lt_irrefl y (hT i)
  obtain ⟨P, hP⟩ := hOnto y x hyx
  obtain ⟨Q, hRaise, hQ⟩ := hTop P x
  have hSocial := hMon P Q x hRaise y hP
  have hpq : ∀ i, (y ≼[Q.1 i] x ↔ y ≼[T.1 i] x) ∧
      (x ≼[Q.1 i] y ↔ x ≼[T.1 i] y) := fun i =>
    ⟨⟨fun _ => (hT i).1, fun _ => (hQ i y hyx).1⟩,
      ⟨fun h => ((hQ i y hyx).2 h).elim, fun h => ((hT i).2 h).elim⟩⟩
  exact ⟨(hIIA Q T x y hpq).mp hSocial.1,
    fun h => hSocial.2 ((hIIA Q T y x fun i => ⟨(hpq i).2, (hpq i).1⟩).mpr h)⟩

/-- On a domain admitting top-raising, nonimposition, positive association, and IIA
imply Pareto. -/
theorem isPareto_of_nonimposition_of_positiveAssociation_of_isIIA_of_topRaisingRich
    [Nonempty N] [TopRaisingRich D]
    (hOnto : IsPairwiseNonimposed F)
    (hMon : IsPositiveAssociation F) (hIIA : IsIIA F) : IsPareto F :=
  isPareto_of_nonimposition_of_positiveAssociation_of_isIIA
    TopRaisingRich.raise hOnto hMon hIIA

/-- Move one alternative to the unique top, preserving all comparisons among the others. -/
def raiseToTop (R : CompletePreference X) (x : X) : CompletePreference X where
  le a b := b = x ∨ (a ≠ x ∧ a ≼[R] b)
  isPreorder := {
    refl := fun a => by
      by_cases h : a = x
      · exact Or.inl h
      · exact Or.inr ⟨h, R.le_refl a⟩
    trans := by
      intro a b c hab hbc
      rcases hbc with hcx | ⟨hbx, hbc⟩
      · exact Or.inl hcx
      · rcases hab with hbx' | ⟨hax, hab⟩
        · exact (hbx hbx').elim
        · exact Or.inr ⟨hax, R.le_trans hab hbc⟩ }
  isTotal := ⟨by
    intro a b
    by_cases ha : a = x
    · exact Or.inr (Or.inl ha)
    by_cases hb : b = x
    · exact Or.inl (Or.inl hb)
    rcases R.total a b with h | h
    · exact Or.inl (Or.inr ⟨ha, h⟩)
    · exact Or.inr (Or.inr ⟨hb, h⟩)⟩

/-- The raised alternative is strictly above every distinct alternative. -/
theorem raiseToTop_strict (R : CompletePreference X) (x y : X) (hyx : y ≠ x) :
    y ≺[raiseToTop R x] x := by
  exact ⟨Or.inl rfl, fun h => h.elim hyx (fun h => h.1 rfl)⟩

/-- Moving an alternative to the top is a global raising operation. -/
theorem raisesAlternative_raiseToTop (P : Profile N fun _ => X) (x : X) :
    RaisesAlternative P (fun i => raiseToTop (P i) x) x := by
  refine ⟨fun i y _ => Or.inl rfl, ?_, ?_⟩
  · intro i y h
    exact raiseToTop_strict (P i) x y fun hyx => by
      subst y
      exact (P i).toPreference.lt_irrefl x h
  · intro i y z hy hz
    change (y ≼[P i] z ↔ z = x ∨ (y ≠ x ∧ y ≼[P i] z))
    exact ⟨fun h => Or.inr ⟨hy, h⟩, fun h => h.elim (fun h => (hz h).elim) And.right⟩

/-- Raising an alternative to the top preserves linear individual preferences. -/
theorem raiseToTop_linear (P : Profile N fun _ => X)
    (hP : P ∈ linearProfiles N X) (x : X) :
    (fun i => raiseToTop (P i) x) ∈ linearProfiles N X := by
  intro i
  refine ⟨?_⟩
  intro a b hab hba
  rcases hab with hbx | ⟨hax, hab⟩ <;> rcases hba with hax' | ⟨hbx', hba⟩
  · exact hax'.trans hbx.symm
  · exact (hbx' hbx).elim
  · exact (hax hax').elim
  · exact (hP i).antisymm a b hab hba

/-- Unrestricted complete-preference profiles admit top-raising. -/
instance topRaisingRich_univ :
    TopRaisingRich (Set.univ : Set (Profile N fun _ => X)) where
  raise P x := ⟨⟨fun i => raiseToTop (P.1 i) x, Set.mem_univ _⟩,
    raisesAlternative_raiseToTop P.1 x, fun i y => raiseToTop_strict (P.1 i) x y⟩

/-- Linear individual rankings admit top-raising. -/
instance topRaisingRich_linearProfiles : TopRaisingRich (linearProfiles N X) where
  raise P x := ⟨⟨fun i => raiseToTop (P.1 i) x, raiseToTop_linear P.1 P.2 x⟩,
    raisesAlternative_raiseToTop P.1 x, fun i y => raiseToTop_strict (P.1 i) x y⟩

/-- Global positive association keeps other comparisons fixed. Here IIA is used to
transfer the social ordering of a pair from a profile with the winner at the top. -/
theorem isDictatorial_of_nonimposition_of_positiveAssociation_of_isIIA
    [Finite N] [TripleRich D] [TopRaisingRich D]
    {a b c : X} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hOnto : IsPairwiseNonimposed F) (hMon : IsPositiveAssociation F)
    (hIIA : IsIIA F) : IsDictatorial F := by
  have := nonempty_of_nonimposition_of_positiveAssociation hab hOnto hMon
  exact TripleRich.isDictatorial hab hac hbc
    (isPareto_of_nonimposition_of_positiveAssociation_of_isIIA_of_topRaisingRich
      hOnto hMon hIIA) hIIA

/-- Choice independence on binary menus: equal individual maximizer sets on the menu imply
equal social maximizer sets on the same menu. Both alternatives remain chosen in a tie. -/
def IsBinaryChoiceIndependent (F : SocialWelfareFunction D) : Prop :=
  ∀ (P Q : {P // P ∈ D}) (x y : X),
    (∀ i, Choice.maximizers (P.1 i) {x, y} = Choice.maximizers (Q.1 i) {x, y}) →
    Choice.maximizers (F P) {x, y} = Choice.maximizers (F Q) {x, y}

private theorem mem_pair_maximizers_left (R : Preference X) (x y : X) :
    x ∈ Choice.maximizers R {x, y} ↔ y ≼[R] x := by
  simp only [Choice.mem_maximizers, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq, true_or, true_and]
  exact and_iff_right (R.le_refl x)

private theorem mem_pair_maximizers_right (R : Preference X) (x y : X) :
    y ∈ Choice.maximizers R {x, y} ↔ x ≼[R] y := by
  rw [Set.pair_comm]
  exact mem_pair_maximizers_left R y x

private theorem pair_maximizers_eq_iff (R S : Preference X) (x y : X) :
    Choice.maximizers R {x, y} = Choice.maximizers S {x, y} ↔
      (y ≼[R] x ↔ y ≼[S] x) ∧ (x ≼[R] y ↔ x ≼[S] y) := by
  constructor
  · intro h
    constructor
    · simpa only [mem_pair_maximizers_left] using Set.ext_iff.mp h x
    · simpa only [mem_pair_maximizers_right] using
        Set.ext_iff.mp h y
  · rintro ⟨hxy, hyx⟩
    ext z
    by_cases hx : z = x
    · subst z
      simpa only [mem_pair_maximizers_left] using hxy
    by_cases hy : z = y
    · subst z
      simpa only [mem_pair_maximizers_right] using hyx
    · simp [Choice.mem_maximizers, hx, hy]

/-- IIA is exactly independence of the maximizer sets on binary menus, on any profile domain. -/
theorem isBinaryChoiceIndependent_iff_isIIA : IsBinaryChoiceIndependent F ↔ IsIIA F := by
  constructor
  · intro h P Q x y hpq
    exact ((pair_maximizers_eq_iff (F P) (F Q) x y).1
      (h P Q x y fun i => (pair_maximizers_eq_iff (P.1 i) (Q.1 i) x y).2 (hpq i))).1
  · intro h P Q x y hpq
    have hpq' := fun i => (pair_maximizers_eq_iff (P.1 i) (Q.1 i) x y).1 (hpq i)
    exact (pair_maximizers_eq_iff (F P) (F Q) x y).2
      ⟨h P Q x y hpq', h P Q y x fun i => ⟨(hpq' i).2, (hpq' i).1⟩⟩

end MathEconLib.SocialChoice
