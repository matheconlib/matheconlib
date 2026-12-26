/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.SocialChoice.ArrowBoundary
public import MathEconLib.SocialChoice.ArrowDispatch

/-!
# Adding one tied profile can destroy a dictator

The domain contains every linear profile of two voters over three alternatives and one
additional profile. At the additional profile, voter 0 ranks `0 < 1 < 2`, while voter 1
is indifferent between `0` and `1`, with both below `2`. The rule follows voter 0 on
all linear profiles and instead ranks `1 < 0 < 2` at the additional profile.

The rule is Pareto and IIA but has no dictator on the enlarged domain. Thus including all
linear profiles alone does not extend Arrow's conclusion to domains that also contain ties.
-/

@[expose] public section

namespace MathEconLibExamples.SocialChoice.ArrowRestricted

open MathEconLib.Preferences MathEconLib.SocialChoice

/-- Voter 0 ranks `0 < 1 < 2`; voter 1 ties `0` and `1`, below `2`. -/
def tiedProfile : Profile (Fin 2) fun _ => Fin 3 :=
  Profile.ofUtility fun i x => if i = 0 then x.val else if x = 2 then 2 else 0

/-- The social ranking `1 < 0 < 2` used at the exceptional tied profile. -/
def flippedPreference : CompletePreference (Fin 3) :=
  CompletePreference.ofUtility fun x => if x = 0 then 1 else if x = 1 then 0 else (2 : ℕ)

/-- Every linear profile, together with exactly one additional tied profile. -/
def enlargedDomain : Set (Profile (Fin 2) fun _ => Fin 3) :=
  insert tiedProfile (linearProfiles (Fin 2) (Fin 3))

theorem linearProfiles_subset_enlargedDomain :
    linearProfiles (Fin 2) (Fin 3) ⊆ enlargedDomain := Set.subset_insert _ _

theorem tiedProfile_not_linear : tiedProfile ∉ linearProfiles (Fin 2) (Fin 3) := by
  intro h
  have heq := (h 1).antisymm 0 1 (by change (0 : ℕ) ≤ 0; decide)
    (by change (0 : ℕ) ≤ 0; decide)
  exact (by decide : (0 : Fin 3) ≠ 1) heq

open Classical in
/-- Follow voter 0 on all linear profiles, and reverse `0` versus `1` at `tiedProfile`. -/
noncomputable def enlargedRule : SocialWelfareFunction enlargedDomain :=
  fun P => if P.1 = tiedProfile then flippedPreference else P.1 0

@[simp]
theorem enlargedRule_tied :
    enlargedRule ⟨tiedProfile, Set.mem_insert _ _⟩ = flippedPreference := by
  simp [enlargedRule]

theorem enlargedRule_linear (P : Profile (Fin 2) fun _ => Fin 3)
    (hP : P ∈ linearProfiles (Fin 2) (Fin 3)) :
    enlargedRule ⟨P, linearProfiles_subset_enlargedDomain hP⟩ = P 0 := by
  have hne : P ≠ tiedProfile := fun h => tiedProfile_not_linear (h ▸ hP)
  simp [enlargedRule, hne]

private theorem flipped_pareto :
    ∀ x y : Fin 3, (∀ i : Fin 2, y ≺[tiedProfile i] x) → y ≺[flippedPreference] x := by
  simp only [tiedProfile, flippedPreference, Profile.ofUtility,
    CompletePreference.toPreference_ofUtility, Preference.ofUtility_lt_iff]
  decide

private theorem flipped_agrees_unless_tied :
    ∀ x y : Fin 3,
      ((x ≼[tiedProfile 1] y ∧ y ≼[tiedProfile 1] x) → x = y) →
      (x ≼[flippedPreference] y ↔ x ≼[tiedProfile 0] y) := by
  simp only [tiedProfile, flippedPreference, Profile.ofUtility,
    CompletePreference.toPreference_ofUtility, Preference.ofUtility_le_iff]
  decide

private theorem flipped_iia_linear (Q : Profile (Fin 2) fun _ => Fin 3)
    (hQ : Q ∈ linearProfiles (Fin 2) (Fin 3)) (x y : Fin 3)
    (h : ∀ i, (y ≼[tiedProfile i] x ↔ y ≼[Q i] x) ∧
      (x ≼[tiedProfile i] y ↔ x ≼[Q i] y)) :
    y ≼[flippedPreference] x ↔ y ≼[Q 0] x := by
  apply (flipped_agrees_unless_tied y x ?_).trans (h 0).1
  intro ht
  exact (hQ 1).antisymm y x ((h 1).1.mp ht.1) ((h 1).2.mp ht.2)

/-- The changed comparison is not unanimous, so the enlarged rule still satisfies Pareto. -/
theorem isPareto_enlargedRule : IsPareto enlargedRule := by
  intro P x y h
  by_cases hP : P.1 = tiedProfile
  · have h' : ∀ i : Fin 2, y ≺[tiedProfile i] x := by simpa only [hP] using h
    simpa [enlargedRule, hP] using flipped_pareto x y h'
  · simpa [enlargedRule, hP] using h 0

/-- No linear profile can reproduce a distinct tied pair; all remaining comparisons agree
with voter 0. Consequently the enlarged rule satisfies IIA. -/
theorem isIIA_enlargedRule : IsIIA enlargedRule := by
  intro P Q x y h
  by_cases hP : P.1 = tiedProfile <;> by_cases hQ : Q.1 = tiedProfile
  · simp [enlargedRule, hP, hQ]
  · have hQlin : Q.1 ∈ linearProfiles (Fin 2) (Fin 3) :=
      (Set.mem_insert_iff.mp Q.2).resolve_left hQ
    have h' : ∀ i, (y ≼[tiedProfile i] x ↔ y ≼[Q.1 i] x) ∧
        (x ≼[tiedProfile i] y ↔ x ≼[Q.1 i] y) := by simpa only [hP] using h
    simpa [enlargedRule, hP, hQ] using flipped_iia_linear Q.1 hQlin x y h'
  · have hPlin : P.1 ∈ linearProfiles (Fin 2) (Fin 3) :=
      (Set.mem_insert_iff.mp P.2).resolve_left hP
    have h' : ∀ i, (y ≼[tiedProfile i] x ↔ y ≼[P.1 i] x) ∧
        (x ≼[tiedProfile i] y ↔ x ≼[P.1 i] y) := by
      intro i
      simpa only [hQ] using And.intro (h i).1.symm (h i).2.symm
    simpa [enlargedRule, hP, hQ] using (flipped_iia_linear P.1 hPlin x y h').symm
  · simpa [enlargedRule, hP, hQ] using (h 0).1

/-- Voter 0 is the only possible dictator on the linear profiles and loses at the tied profile. -/
theorem not_isDictatorial_enlargedRule : ¬ IsDictatorial enlargedRule := by
  rintro ⟨i, hi⟩
  let G : SocialWelfareFunction (linearProfiles (Fin 2) (Fin 3)) := fun P => P.1 0
  have hiG : IsDictator G i := by
    intro P x y h
    have hs := hi ⟨P.1, linearProfiles_subset_enlargedDomain P.2⟩ x y h
    rwa [enlargedRule_linear P.1 P.2] at hs
  have hzero : IsDictator G 0 := fun _ _ _ h => h
  have hi0 : i = 0 := hiG.unique Set.Subset.rfl hzero
  subst i
  have hs := hi ⟨tiedProfile, Set.mem_insert _ _⟩ 0 1 (by
    change (0 : ℕ) ≤ 1 ∧ ¬ (1 : ℕ) ≤ 0
    decide)
  rw [enlargedRule_tied] at hs
  exact (by change ¬ ((1 : ℕ) ≤ 0 ∧ ¬ (0 : ℕ) ≤ 1); decide :
    ¬ (0 : Fin 3) ≺[flippedPreference] 1) hs

/-- Three alternatives and two voters admit a Pareto, IIA, nondictatorial rule on a domain
consisting of all linear profiles and one tied profile. -/
theorem exists_pareto_iia_not_dictatorial_enlargedDomain :
    ∃ F : SocialWelfareFunction
      (insert tiedProfile (linearProfiles (Fin 2) (Fin 3))),
      IsPareto F ∧ IsIIA F ∧ ¬ IsDictatorial F :=
  ⟨enlargedRule, isPareto_enlargedRule, isIIA_enlargedRule,
    not_isDictatorial_enlargedRule⟩

/-- The missing property is the ability to extend the observed tie to new triples. -/
theorem not_tripleRich_enlargedDomain : ¬ TripleRich enlargedDomain := by
  intro h
  have h₁ : (0 : Fin 3) ≠ 1 := by decide
  have h₂ : (0 : Fin 3) ≠ 2 := by decide
  have h₃ : (1 : Fin 3) ≠ 2 := by decide
  exact not_isDictatorial_enlargedRule
    (arrow h₁ h₂ h₃ isPareto_enlargedRule isIIA_enlargedRule)

end MathEconLibExamples.SocialChoice.ArrowRestricted
