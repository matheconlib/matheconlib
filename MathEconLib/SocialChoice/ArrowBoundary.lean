/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.SocialChoice.Arrow
public import MathEconLib.SocialChoice.ArrowRepresentation
public import Mathlib.Logic.Equiv.Basic

/-!
# Boundaries of Arrow's theorem

On domains containing all linear profiles, a dictator is unique and dictatorship conflicts
with anonymity when there are at least two voters and alternatives. With two alternatives,
majority rule is a complete social preference and satisfies Pareto, IIA, and anonymity.
-/

@[expose] public section

namespace MathEconLib.SocialChoice

open MathEconLib.Preferences

universe u v

variable {N : Type u} {X : Type v} {D : Set (Profile N fun _ => X)}
  {F : SocialWelfareFunction D}

private theorem exists_linearProfile_opposite {i j : N} (hij : i ≠ j)
    {x y : X} (hxy : x ≠ y) :
    ∃ P ∈ linearProfiles N X, x ≺[P i] y ∧ y ≺[P j] x := by
  classical
  let r : N → X → ℕ := fun k z =>
    if k = i then (if z = y then 1 else 0) else (if z = x then 1 else 0)
  obtain ⟨P, hP, hr⟩ := exists_mem_linearProfiles_lt_of_lt r
  exact ⟨P, hP, hr i y x (by simp [r, hxy]),
    hr j x y (by simp [r, hij.symm, hxy.symm])⟩

/-- A dictator is unique on a domain containing all linear profiles with at least two
alternatives. -/
theorem IsDictator.unique [Nontrivial X] (hD : linearProfiles N X ⊆ D)
    {i j : N} (hi : IsDictator F i) (hj : IsDictator F j) : i = j := by
  by_contra hij
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  obtain ⟨P, hP, hixy, hjyx⟩ := exists_linearProfile_opposite hij hxy
  exact (F ⟨P, hD hP⟩).lt_asymm (hi ⟨P, hD hP⟩ x y hixy)
    (hj ⟨P, hD hP⟩ y x hjyx)

/-- Anonymity rules out dictators when the domain contains every linear profile and there
are at least two voters and alternatives. No finiteness assumption is needed. -/
theorem IsAnonymous.not_isDictatorial [Nontrivial N] [Nontrivial X]
    (hA : IsAnonymous F) (hD : linearProfiles N X ⊆ D) : ¬ IsDictatorial F := by
  classical
  rintro ⟨i, hi⟩
  obtain ⟨j, hji⟩ := exists_ne i
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  obtain ⟨P, hP, hixy, hjyx⟩ := exists_linearProfile_opposite hji.symm hxy
  have hswap := hD (reindexAgents_mem_linearProfiles hP (Equiv.swap i j))
  have hreverse := hi ⟨P.reindexAgents (Equiv.swap i j), hswap⟩ y x (by
    change y ≺[P ((Equiv.swap i j) i)] x
    rw [Equiv.swap_apply_left]
    exact hjyx)
  rw [hA (Equiv.swap i j) ⟨P, hD hP⟩ hswap] at hreverse
  exact (F ⟨P, hD hP⟩).lt_asymm (hi ⟨P, hD hP⟩ x y hixy) hreverse

/-- A dictator prevents anonymity on any domain containing all linear profiles. -/
theorem IsDictatorial.not_isAnonymous [Nontrivial N] [Nontrivial X]
    (hF : IsDictatorial F) (hD : linearProfiles N X ⊆ D) : ¬ IsAnonymous F :=
  fun hA => hA.not_isDictatorial hD hF

/-- Arrow's theorem excludes anonymity on linear profiles with three alternatives. -/
theorem not_isAnonymous_of_isPareto_of_isIIA [Finite N] [Nontrivial N]
    {F : SocialWelfareFunction (linearProfiles N X)} {a b c : X}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hP : IsPareto F) (hI : IsIIA F) :
    ¬ IsAnonymous F := by
  let : Nontrivial X := ⟨⟨a, b, hab⟩⟩
  exact (isDictatorial_of_isPareto_of_isIIA hab hac hbc hP hI).not_isAnonymous
    Set.Subset.rfl

/-- Arrow's theorem excludes anonymity on all complete profiles with three alternatives. -/
theorem not_isAnonymous_of_isPareto_of_isIIA_univ [Finite N] [Nontrivial N]
    {F : SocialWelfareFunction (Set.univ : Set (Profile N fun _ => X))} {a b c : X}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hP : IsPareto F) (hI : IsIIA F) :
    ¬ IsAnonymous F := by
  let : Nontrivial X := ⟨⟨a, b, hab⟩⟩
  exact (isDictatorial_of_isPareto_of_isIIA_univ hab hac hbc hP hI).not_isAnonymous
    (Set.subset_univ _)

/-- With at most two alternatives, majority rule is transitive and defines a social welfare
function on any domain, including profiles with individual indifferences. -/
noncomputable def binaryMajorityRule [Fintype N] (a b : X)
    (hX : ∀ z, z = a ∨ z = b) (D : Set (Profile N fun _ => X)) :
    SocialWelfareFunction D := fun P =>
  { le := majority P.1
    isPreorder :=
      { refl := majority_self P.1
        trans := fun x y z hxy hyz => by
          rcases hX x with rfl | rfl <;> rcases hX y with rfl | rfl <;>
            rcases hX z with rfl | rfl <;> first | assumption | exact majority_self P.1 _ }
    isTotal := ⟨majority_total P.1⟩ }

@[simp]
theorem binaryMajorityRule_le_iff [Fintype N] (a b : X) (hX : ∀ z, z = a ∨ z = b)
    (P : {P // P ∈ D}) (x y : X) :
    x ≼[binaryMajorityRule a b hX D P] y ↔ majority P.1 x y := Iff.rfl

/-- Binary majority rule is anonymous on every domain. -/
theorem isAnonymous_binaryMajorityRule [Fintype N] (a b : X)
    (hX : ∀ z, z = a ∨ z = b) : IsAnonymous (binaryMajorityRule a b hX D) := by
  intro σ P hσ
  ext x y
  exact majority_reindexAgents σ P.1 x y

/-- Binary majority rule preserves unanimous strict preference in a nonempty electorate. -/
theorem isPareto_binaryMajorityRule [Fintype N] [Nonempty N] (a b : X)
    (hX : ∀ z, z = a ∨ z = b) : IsPareto (binaryMajorityRule a b hX D) := by
  intro P x y h
  exact (binaryMajorityRule a b hX D P).not_le.1 (not_majority_of_forall_lt h)

/-- Binary majority rule satisfies IIA on every domain. -/
theorem isIIA_binaryMajorityRule [Fintype N] (a b : X)
    (hX : ∀ z, z = a ∨ z = b) : IsIIA (binaryMajorityRule a b hX D) := by
  intro P Q x y h
  exact majority_congr h

/-- With two alternatives and at least two voters, majority gives an anonymous, Pareto,
IIA, nondictatorial social welfare function on every domain containing linear profiles. -/
theorem exists_anonymous_pareto_iia_not_dictatorial_of_two [Finite N] [Nontrivial N]
    {a b : X} (hab : a ≠ b) (hX : ∀ z, z = a ∨ z = b)
    (hD : linearProfiles N X ⊆ D) :
    ∃ F : SocialWelfareFunction D,
      IsAnonymous F ∧ IsPareto F ∧ IsIIA F ∧ ¬ IsDictatorial F := by
  let : Nontrivial X := ⟨⟨a, b, hab⟩⟩
  let := Fintype.ofFinite N
  have hA := isAnonymous_binaryMajorityRule (D := D) a b hX
  exact ⟨binaryMajorityRule a b hX D, hA, isPareto_binaryMajorityRule a b hX,
    isIIA_binaryMajorityRule a b hX, hA.not_isDictatorial hD⟩

/-- A two-alternative counterexample on all complete profiles. -/
theorem exists_anonymous_pareto_iia_not_dictatorial_bool_univ [Finite N] [Nontrivial N] :
    ∃ F : SocialWelfareFunction (Set.univ : Set (Profile N fun _ => Bool)),
      IsAnonymous F ∧ IsPareto F ∧ IsIIA F ∧ ¬ IsDictatorial F :=
  exists_anonymous_pareto_iia_not_dictatorial_of_two (a := true) (b := false)
    (by decide) (fun z => by cases z <;> simp) (Set.subset_univ _)

/-- A two-alternative counterexample on all linear profiles. -/
theorem exists_anonymous_pareto_iia_not_dictatorial_bool_linearProfiles
    [Finite N] [Nontrivial N] :
    ∃ F : SocialWelfareFunction (linearProfiles N Bool),
      IsAnonymous F ∧ IsPareto F ∧ IsIIA F ∧ ¬ IsDictatorial F :=
  exists_anonymous_pareto_iia_not_dictatorial_of_two (a := true) (b := false)
    (by decide) (fun z => by cases z <;> simp) Set.Subset.rfl

/-- With an alternative, Pareto and the absence of a dictator require
at least two voters. This implication uses neither independence nor triple richness. -/
theorem nontrivial_of_isPareto_of_not_isDictatorial (a : X)
    (hD : linearProfiles N X ⊆ D) (hp : IsPareto F) (hn : ¬ IsDictatorial F) : Nontrivial N := by
  rcases subsingleton_or_nontrivial N with hs | ht
  · exfalso
    cases isEmpty_or_nonempty N with
    | inl h =>
      let P : Profile N fun _ => X := fun i => isEmptyElim i
      have hP : P ∈ linearProfiles N X := fun i => isEmptyElim i
      exact (hp ⟨P, hD hP⟩ a a (fun i => isEmptyElim i)).2 ((F ⟨P, hD hP⟩).le_refl a)
    | inr h =>
      obtain ⟨i⟩ := h
      apply hn
      refine ⟨i, fun P x y hi => hp P y x ?_⟩
      intro j
      rwa [Subsingleton.elim j i]
  · exact ht

/-- Sharp joint boundary in the numbers of voters and alternatives. For two named distinct
alternatives, the only escapes from Arrow are a binary agenda or an infinite electorate,
and in either case at least two voters are needed. -/
theorem exists_nondictatorial_iff_infinite_or_binary [TripleRich D]
    {a b : X} (hab : a ≠ b) (hD : linearProfiles N X ⊆ D) :
    (∃ F : SocialWelfareFunction D, IsPareto F ∧ IsIIA F ∧ ¬ IsDictatorial F) ↔
      Nontrivial N ∧ (Infinite N ∨ ∀ z : X, z = a ∨ z = b) := by
  constructor
  · rintro ⟨F, hp, hi, hn⟩
    refine ⟨nontrivial_of_isPareto_of_not_isDictatorial a hD hp hn, ?_⟩
    by_cases h : ∀ z : X, z = a ∨ z = b
    · exact Or.inr h
    push Not at h
    obtain ⟨c, hca, hcb⟩ := h
    exact Or.inl ((exists_nondictatorial_iff_infinite D hab hca.symm hcb.symm).mp
      ⟨F, hp, hi, hn⟩)
  · rintro ⟨hN, h⟩
    have : Nontrivial X := ⟨a, b, hab⟩
    by_cases hInf : Infinite N
    · exact exists_isPareto_isIIA_not_isDictatorial hD
    have : Finite N := not_infinite_iff_finite.mp hInf
    obtain ⟨F, _, hp, hi, hn⟩ :=
      exists_anonymous_pareto_iia_not_dictatorial_of_two hab (h.resolve_left hInf) hD
    exact ⟨F, hp, hi, hn⟩

end MathEconLib.SocialChoice
