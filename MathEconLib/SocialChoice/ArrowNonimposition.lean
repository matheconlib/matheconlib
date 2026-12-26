/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.SocialChoice.MixedProfiles

/-!
# Weak nonimposition and nonnull social welfare

Pair amalgamation lets IIA propagate one attainable strict social comparison to every
ordered pair, provided every weak comparison is attainable. Mixed domains admit amalgamation
including ties for voters who are not required to be strict.
-/

@[expose] public section

namespace MathEconLib.SocialChoice
open MathEconLib.Preferences

universe u v
variable {N : Type u} {X : Type v} {D : Set (Profile N fun _ => X)}

/-- Two profiles agree on both directions of one individual comparison. -/
def PairAgreement (P Q : Profile N fun _ => X) (x y : X) : Prop :=
  ∀ i, (x ≼[P i] y ↔ x ≼[Q i] y) ∧ (y ≼[P i] x ↔ y ≼[Q i] x)

/-- Two overlapping pair comparisons can be realized simultaneously, retaining all ties. -/
class PairAmalgamation (D : Set (Profile N fun _ => X)) : Prop where
  amalgamate : ∀ (P Q : {P // P ∈ D}) {x y z : X}, x ≠ y → x ≠ z → y ≠ z →
    ∃ R : {P // P ∈ D}, PairAgreement R.1 P.1 x y ∧ PairAgreement R.1 Q.1 y z

/-- Every weak social comparison is attainable at some admissible profile. -/
def IsWeaklyNonimposed (F : SocialWelfareFunction D) : Prop :=
  ∀ x y : X, ∃ P, x ≼[F P] y

/-- Some admissible profile has a strict social comparison. -/
def IsNonNull (F : SocialWelfareFunction D) : Prop :=
  ∃ (x y : X), ∃ P, x ≺[F P] y

private theorem refinement_agrees {P : Profile N fun _ => X} {r : N → X → ℕ}
    (hr : ∀ i a b, r i b < r i a → b ≺[P i] a) (i : N) (x y : X)
    (hne : r i x ≠ r i y) :
    (x ≼[P i] y ↔ r i x ≤ r i y) ∧ (y ≼[P i] x ↔ r i y ≤ r i x) := by
  rcases lt_or_gt_of_ne hne with h | h
  · have hs := hr i y x h
    exact ⟨iff_of_true hs.1 h.le, iff_of_false hs.2 h.not_ge⟩
  · have hs := hr i x y h
    exact ⟨iff_of_false hs.2 h.not_ge, iff_of_true hs.1 h.le⟩

instance pairAmalgamation_mixedProfiles (strict : Set N) :
    PairAmalgamation (mixedProfiles strict X) where
  amalgamate P Q {x y z} hxy hxz hyz := by
    classical
    let a : N → ℕ := fun i => if x ≼[P.1 i] y then
      (if y ≼[P.1 i] x then 2 else 1) else 3
    let c : N → ℕ := fun i => if z ≼[Q.1 i] y then
      (if y ≼[Q.1 i] z then 2 else 0) else 4
    let r : N → X → ℕ := fun i t => if t = x then a i else if t = z then c i else 2
    have rx (i) : r i x = a i := by simp [r]
    have ry (i) : r i y = 2 := by simp [r, hxy.symm, hyz]
    have rz (i) : r i z = c i := by simp [r, hxz.symm]
    have ha (i) : (a i ≤ 2 ↔ x ≼[P.1 i] y) ∧ (2 ≤ a i ↔ y ≼[P.1 i] x) := by
      have ht := (P.1 i).total x y
      by_cases h : x ≼[P.1 i] y <;> by_cases h' : y ≼[P.1 i] x <;>
        simp_all [a]
    have hc (i) : (2 ≤ c i ↔ y ≼[Q.1 i] z) ∧ (c i ≤ 2 ↔ z ≼[Q.1 i] y) := by
      have ht := (Q.1 i).total y z
      by_cases h : z ≼[Q.1 i] y <;> by_cases h' : y ≼[Q.1 i] z <;>
        simp_all [c]
    obtain ⟨L, hL, hr⟩ := exists_mem_linearProfiles_lt_of_lt r
    let R : Profile N fun _ => X := fun i => if i ∈ strict then L i else
      CompletePreference.ofUtility (r i)
    have hR : R ∈ mixedProfiles strict X := by
      intro i hi
      simpa only [R, ite_eq_left hi] using hL i
    refine ⟨⟨R, hR⟩, ?_, ?_⟩
    · intro i
      by_cases hi : i ∈ strict
      · have hne : r i x ≠ r i y := by
          rw [rx, ry]
          intro he
          exact hxy ((P.2 i hi).antisymm x y
            ((ha i).1.mp he.le) ((ha i).2.mp he.ge))
        have h := refinement_agrees hr i x y hne
        simpa only [R, ite_eq_left hi, rx, ry] using
          And.intro (h.1.trans (by simpa only [rx, ry] using (ha i).1))
            (h.2.trans (by simpa only [rx, ry] using (ha i).2))
      · simp only [R, ite_eq_right hi]
        change (r i x ≤ r i y ↔ x ≼[P.1 i] y) ∧ (r i y ≤ r i x ↔ y ≼[P.1 i] x)
        simpa only [rx, ry] using ha i
    · intro i
      by_cases hi : i ∈ strict
      · have hne : r i y ≠ r i z := by
          rw [ry, rz]
          intro he
          exact hyz ((Q.2 i hi).antisymm y z
            ((hc i).1.mp he.le) ((hc i).2.mp he.ge))
        have h := refinement_agrees hr i y z hne
        simpa only [R, ite_eq_left hi, ry, rz] using
          And.intro (h.1.trans (by simpa only [ry, rz] using (hc i).1))
            (h.2.trans (by simpa only [ry, rz] using (hc i).2))
      · simp only [R, ite_eq_right hi]
        change (r i y ≤ r i z ↔ y ≼[Q.1 i] z) ∧ (r i z ≤ r i y ↔ z ≼[Q.1 i] y)
        simpa only [ry, rz] using hc i

instance pairAmalgamation_univ : PairAmalgamation (Set.univ : Set (Profile N fun _ => X)) := by
  rw [← mixedProfiles_empty]
  infer_instance

instance pairAmalgamation_linearProfiles : PairAmalgamation (linearProfiles N X) := by
  rw [← mixedProfiles_univ]
  infer_instance

private theorem social_strict_transfer {F : SocialWelfareFunction D} (hIIA : IsIIA F)
    (P Q : {P // P ∈ D}) {x y : X} (h : PairAgreement P.1 Q.1 x y) :
    x ≺[F P] y ↔ x ≺[F Q] y :=
  and_congr (hIIA P Q y x h) (not_congr (hIIA P Q x y fun i => ⟨(h i).2, (h i).1⟩))

/-- Weak nonimposition and a nonnull outcome strengthen to strict pairwise nonimposition
under IIA when the domain admits pair amalgamation and three distinct alternatives. -/
theorem isPairwiseNonimposed_of_isIIA_of_weaklyNonimposed_of_nonNull
    [PairAmalgamation D] {F : SocialWelfareFunction D} {a b c : X}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hIIA : IsIIA F) (hWeak : IsWeaklyNonimposed F) (hNonNull : IsNonNull F) :
    IsPairwiseNonimposed F := by
  obtain ⟨x, y, P, hP⟩ := hNonNull
  have hxy : x ≠ y := by rintro rfl; exact (F P).toPreference.lt_irrefl x hP
  have right : ∀ {x y z : X}, x ≠ y → x ≠ z → y ≠ z →
      (∃ P, x ≺[F P] y) → ∃ P, x ≺[F P] z := by
    intro x y z hxy hxz hyz h
    obtain ⟨P, hP⟩ := h
    obtain ⟨Q, hQ⟩ := hWeak y z
    obtain ⟨R, hRP, hRQ⟩ := PairAmalgamation.amalgamate P Q hxy hxz hyz
    exact ⟨R, (F R).lt_of_lt_of_le ((social_strict_transfer hIIA R P hRP).mpr hP)
      ((hIIA R Q z y hRQ).mpr hQ)⟩
  have left : ∀ {x y z : X}, x ≠ y → x ≠ z → y ≠ z →
      (∃ P, x ≺[F P] y) → ∃ P, z ≺[F P] y := by
    intro x y z hxy hxz hyz h
    obtain ⟨P, hP⟩ := h
    obtain ⟨Q, hQ⟩ := hWeak z x
    obtain ⟨R, hRQ, hRP⟩ := PairAmalgamation.amalgamate Q P hxz.symm hyz.symm hxy
    exact ⟨R, (F R).lt_of_le_of_lt ((hIIA R Q x z hRQ).mpr hQ)
      ((social_strict_transfer hIIA R P hRP).mpr hP)⟩
  exact fun u v huv => of_pair_expansion (exists_third_of_ne hab hac hbc)
    right left hxy ⟨P, hP⟩ huv

/-- Finite-electorate polarity under weak nonimposition, nonnullity, and IIA. -/
theorem isDictatorial_or_isInverselyDictatorial_of_isIIA_of_weaklyNonimposed_of_nonNull
    [PairAmalgamation D] [TripleRich D] [Finite N]
    {F : SocialWelfareFunction D} {a b c : X}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hIIA : IsIIA F) (hWeak : IsWeaklyNonimposed F) (hNonNull : IsNonNull F) :
    IsDictatorial F ∨ IsInverselyDictatorial F :=
  isDictatorial_or_isInverselyDictatorial_of_isIIA_of_pairwiseNonimposed hab hac hbc hIIA
    (isPairwiseNonimposed_of_isIIA_of_weaklyNonimposed_of_nonNull hab hac hbc hIIA hWeak hNonNull)

/-- Every social comparison is a tie at every admissible profile. -/
def IsUniversallyIndifferent (F : SocialWelfareFunction D) : Prop :=
  ∀ (P : {P // P ∈ D}) (x y : X), x ~[F P] y

/-- A complete social preference has no strict comparison precisely when all pairs tie. -/
theorem not_isNonNull_iff_universallyIndifferent {F : SocialWelfareFunction D} :
    ¬ IsNonNull F ↔ IsUniversallyIndifferent F := by
  constructor
  · intro hn P x y
    exact ⟨Classical.byContradiction fun h => hn ⟨y, x, P, (F P).not_le.mp h⟩,
      Classical.byContradiction fun h => hn ⟨x, y, P, (F P).not_le.mp h⟩⟩
  · rintro ht ⟨x, y, P, h⟩
    exact h.2 (ht P x y).2

/-- With weak nonimposition alone, universal indifference remains a possible outcome. -/
theorem indifferent_or_dictatorial_or_inverselyDictatorial_of_weaklyNonimposed_of_isIIA
    [PairAmalgamation D] [TripleRich D] [Finite N]
    {F : SocialWelfareFunction D} {a b c : X}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hWeak : IsWeaklyNonimposed F) (hIIA : IsIIA F) :
    IsUniversallyIndifferent F ∨ IsDictatorial F ∨ IsInverselyDictatorial F := by
  by_cases hn : IsNonNull F
  · exact Or.inr
      (isDictatorial_or_isInverselyDictatorial_of_isIIA_of_weaklyNonimposed_of_nonNull
        hab hac hbc hIIA hWeak hn)
  · exact Or.inl (not_isNonNull_iff_universallyIndifferent.mp hn)

end MathEconLib.SocialChoice
