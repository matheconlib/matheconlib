/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.SocialChoice.ArrowUltrafilter
public import MathEconLib.SocialChoice.UltrafilterRule

/-!
# What the decisive coalitions determine

On a strict domain the ultrafilter gives the entire rule. With individual ties the rule may
refine its comparisons. The only additional independence checks concern the pairs left tied
by the ultrafilter. The decomposition below is an equivalence for a given social welfare
function, which already supplies transitivity. Arbitrary pairwise tie breakers need not do so.

A single weak social victory against unanimous opposition by the rest of the electorate
tests whether a coalition is decisive. This gives a finite-witness criterion for dictatorship
without a finiteness assumption on the electorate. On every triple-rich domain with at least
three alternatives a nondictatorial Pareto and independent rule exists exactly when the
electorate is infinite.
-/

@[expose] public section

namespace MathEconLib.SocialChoice
open MathEconLib.Preferences

variable {N X : Type*} {D : Set (Profile N fun _ => X)} {F G : SocialWelfareFunction D}
  {a b c : X} {U : Ultrafilter N}

/-- Every strict comparison made by the reference rule `G` survives under `F`. -/
def PreservesStrict (F G : SocialWelfareFunction D) : Prop :=
  ∀ (P : {P // P ∈ D}) (x y : X), x ≺[G P] y → x ≺[F P] y

/-- Independence for `F` on those comparisons that `G` leaves tied. -/
def IndependentOnTies (F G : SocialWelfareFunction D) : Prop :=
  ∀ (P Q : {P // P ∈ D}) (x y : X), y ~[G P] x →
    (∀ i, (y ≼[P.1 i] x ↔ y ≼[Q.1 i] x) ∧ (x ≼[P.1 i] y ↔ x ≼[Q.1 i] y)) →
    (y ≼[F P] x ↔ y ≼[F Q] x)

/-- For a refinement of an independent rule, only tie breaking can violate IIA. -/
theorem PreservesStrict.isIIA_iff (hr : PreservesStrict F G) (hI : IsIIA G) :
    IsIIA F ↔ IndependentOnTies F G := by
  refine ⟨fun h P Q x y _ => h P Q x y, ?_⟩
  intro ht P Q x y hp
  have h₁ := hI P Q x y hp
  have h₂ := hI P Q y x fun i => ⟨(hp i).2, (hp i).1⟩
  by_cases hy : y ≼[G P] x
  · by_cases hx : x ≼[G P] y
    · exact ht P Q x y ⟨hy, hx⟩ hp
    · exact iff_of_true (hr P y x ⟨hy, hx⟩).1
        (hr Q y x ⟨h₁.mp hy, fun h => hx (h₂.mpr h)⟩).1
  · exact iff_of_false (hr P x y ((G P).not_le.mp hy)).2
      (hr Q x y ((G Q).not_le.mp (fun h => hy (h₁.mpr h)))).2

/-- Strict refinement of a Pareto rule preserves Pareto. -/
theorem PreservesStrict.isPareto (hr : PreservesStrict F G) (hP : IsPareto G) :
    IsPareto F := fun P x y h => hr P y x (hP P x y h)

/-- Every ultrafilter-large set is decisive for a refinement of its rule. -/
theorem PreservesStrict.decisive (hr : PreservesStrict F (ultrafilterRule U D))
    {S : Set N} (hs : S ∈ U) : IsDecisiveCoalition F S := by
  intro P x y _ h
  exact hr P x y ((ultrafilterRule_lt_iff U P x y).2
    (Filter.mem_of_superset hs fun i hi => h i hi))

variable [TripleRich D]

/-- The decisive ultrafilter records every strict comparison it can force. -/
theorem preservesStrict_decisiveUltrafilter (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hP : IsPareto F) (hI : IsIIA F) :
    PreservesStrict F (ultrafilterRule (decisiveUltrafilter hab hac hbc hP hI) D) := by
  intro P x y hxy
  have he : x ≠ y := by
    rintro rfl
    exact hxy.2 hxy.1
  have hs := (ultrafilterRule_lt_iff _ P x y).1 hxy
  exact (mem_decisiveUltrafilter hab hac hbc hP hI).1 hs P x y he (fun _ h => h)

/-- Any ultrafilter whose strict comparisons survive is the decisive ultrafilter. -/
theorem PreservesStrict.eq_decisiveUltrafilter (hr : PreservesStrict F (ultrafilterRule U D))
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hP : IsPareto F) (hI : IsIIA F) :
    U = decisiveUltrafilter hab hac hbc hP hI :=
  (Ultrafilter.eq_of_le (f := decisiveUltrafilter hab hac hbc hP hI) (g := U)
    fun _ hs => hr.decisive hs).symm

/-- Exact characterization with ties. No restriction on electorate size. -/
theorem isPareto_isIIA_iff_unique_ultrafilter_refinement
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    IsPareto F ∧ IsIIA F ↔ ∃! U : Ultrafilter N,
      PreservesStrict F (ultrafilterRule U D) ∧ IndependentOnTies F (ultrafilterRule U D) := by
  constructor
  · rintro ⟨hP, hI⟩
    have hr := preservesStrict_decisiveUltrafilter hab hac hbc hP hI
    exact ⟨_, ⟨hr, (hr.isIIA_iff (isIIA_ultrafilterRule _)).1 hI⟩,
      fun _ h => h.1.eq_decisiveUltrafilter hab hac hbc hP hI⟩
  · rintro ⟨U, ⟨hr, ht⟩, _⟩
    exact ⟨hr.isPareto (isPareto_ultrafilterRule U),
      (hr.isIIA_iff (isIIA_ultrafilterRule U)).2 ht⟩

/-- When every voter ranks strictly, the ultrafilter determines the entire social ranking. -/
theorem isPareto_isIIA_iff_unique_ultrafilter (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hD : D ⊆ linearProfiles N X) :
    IsPareto F ∧ IsIIA F ↔ ∃! U : Ultrafilter N, F = ultrafilterRule U D := by
  constructor
  · rintro ⟨hP, hI⟩
    let V := decisiveUltrafilter hab hac hbc hP hI
    have hr := preservesStrict_decisiveUltrafilter hab hac hbc hP hI
    refine ⟨V, ?_, fun U hu => ?_⟩
    · funext P
      apply CompletePreference.ext
      intro x y
      by_cases hxy : x = y
      · subst y
        exact iff_of_true ((F P).le_refl x) ((ultrafilterRule V D P).le_refl x)
      constructor
      · intro h
        by_contra hn
        exact (hr P y x ((ultrafilterRule V D P).not_le.mp hn)).2 h
      · intro h
        exact (hr P x y ((ultrafilterRule_lt_iff V P x y).2
          (Filter.mem_of_superset ((ultrafilterRule_le_iff V P x y).1 h)
            fun i hi => (le_iff_lt_of_mem_linearProfiles (hD P.2) hxy i).1 hi))).1
    · have hr' : PreservesStrict F (ultrafilterRule U D) := by
        rw [hu]
        exact fun _ _ _ h => h
      exact hr'.eq_decisiveUltrafilter hab hac hbc hP hI
  · rintro ⟨U, rfl, _⟩
    exact ⟨isPareto_ultrafilterRule U, isIIA_ultrafilterRule U⟩

/-- On a given pair, a finite group can keep society from ranking against it even
when everyone outside the group votes strictly the other way. -/
def HasFiniteWinningSplit (F : SocialWelfareFunction D) (a b : X) : Prop :=
  ∃ S : Set N, S.Finite ∧ ∃ P : {P // P ∈ D}, SplitVote P.1 S a b ∧ a ≼[F P] b

/-- One finite-sided vote on one specified pair detects dictatorship, even for infinitely
many voters. The pair need not be chosen after seeing the rule. -/
theorem isDictatorial_iff_hasFiniteWinningSplit (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hP : IsPareto F) (hI : IsIIA F) : IsDictatorial F ↔ HasFiniteWinningSplit F a b := by
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨P, hp, hs⟩ := TripleRich.exists_splitVote D hab hac hbc {i}
    exact ⟨{i}, Set.finite_singleton i, ⟨P, hp⟩, hs, (hi ⟨P, hp⟩ a b (hs.1 i rfl)).1⟩
  · rintro ⟨S, hf, P, hs, h⟩
    exact (isDictatorial_iff_finite_decisive hab hac hbc hP hI).2
      ⟨S, hf, (hs.isDecisiveCoalition_iff (P := P) hab hac hbc hP hI).2 h⟩

/-- Exact finite-electorate characterization allowing ties. A dictator's strict preferences
survive, and the social comparisons on that voter's ties satisfy independence. -/
theorem isPareto_isIIA_iff_dictator_with_independent_ties [Finite N]
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    IsPareto F ∧ IsIIA F ↔ ∃ i, IsDictator F i ∧ IndependentOnTies F (fun P => P.1 i) := by
  have hp (i : N) : IsIIA (D := D) (fun P => P.1 i) := fun _ _ _ _ h => (h i).1
  constructor
  · rintro ⟨hP, hI⟩
    obtain ⟨i, hi⟩ := TripleRich.isDictatorial hab hac hbc hP hI
    exact ⟨i, hi, fun P Q x y _ => hI P Q x y⟩
  · rintro ⟨i, hi, ht⟩
    have hr : PreservesStrict F (fun P => P.1 i) := hi
    exact ⟨hi.isPareto, (hr.isIIA_iff (hp i)).2 ht⟩

/-- Arrow's impossibility holds exactly for finite electorates on a triple-rich domain.
For infinitely many voters a free ultrafilter gives a rule ignoring all finite changes. -/
theorem exists_nondictatorial_iff_infinite (D : Set (Profile N fun _ => X)) [TripleRich D]
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (∃ F : SocialWelfareFunction D, IsPareto F ∧ IsIIA F ∧ ¬ IsDictatorial F) ↔ Infinite N := by
  constructor
  · rintro ⟨F, hP, hI, hn⟩
    rw [← not_finite_iff_infinite]
    intro hfin
    exact hn (TripleRich.isDictatorial hab hac hbc hP hI)
  · intro hInf
    refine ⟨ultrafilterRule (Filter.hyperfilter N) D, isPareto_ultrafilterRule _,
      isIIA_ultrafilterRule _, ?_⟩
    rintro ⟨i, hi⟩
    obtain ⟨P, hP, hs⟩ := TripleRich.exists_splitVote D hab hac hbc {i}
    have h := (ultrafilterRule_lt_iff (Filter.hyperfilter N) (D := D) ⟨P, hP⟩ a b).mp
      (hi ⟨P, hP⟩ a b (hs.1 i rfl))
    apply (Set.finite_singleton i).notMem_hyperfilter
    exact Filter.mem_of_superset h fun j hj => by
      by_contra hn
      exact (P j).lt_asymm (hs.2 j hn) hj

end MathEconLib.SocialChoice
