/-
Copyright (c) 2026 Ritik Jain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ritik Jain
-/
module

import MathEconLib.SocialChoice
import MathEconLib.Preferences.Representation.Finite

/-!
# Public Social Choice Interfaces

These compile-time checks pin the headline statements of the social choice layer through the
umbrella import `MathEconLib.SocialChoice`.

## Checks

* Domains — a social welfare function on linear profiles is a function on the subtype of strict
  individual profiles.
* Orientation — `supporters P x y` collects the agents with `y ≺[P i] x`, and `majority P x y`
  compares the two counts.
* Arrow — the impossibility theorem, Proposition 20.1, and the version for a finite type.
* Majority and May — the Condorcet paradox and May's theorem with its converse.

## Tags

social choice, public api, Arrow's theorem, May's theorem
-/

set_option linter.privateModule false

namespace MathEconLib.SocialChoice.Tests

open scoped MathEconLib.Preferences
open MathEconLib.Preferences MathEconLib.SocialChoice

variable {N : Type*} {X : Type*}

example : SocialWelfareFunction (linearProfiles N X) =
    ({P // P ∈ linearProfiles N X} → CompletePreference X) := rfl

example (P : Profile N fun _ => X) : P ∈ linearProfiles N X ↔ ∀ i, Std.Antisymm (P i).le :=
  Iff.rfl

example [Fintype N] (P : Profile N fun _ => X) (x y : X) (i : N) :
    i ∈ supporters P x y ↔ y ≺[P i] x := mem_supporters

example [Fintype N] (P : Profile N fun _ => X) (x y : X) :
    majority P x y ↔ (supporters P x y).card ≤ (supporters P y x).card := majority_apply P x y

example {D : Set (Profile N fun _ => X)} {F : SocialWelfareFunction D} {i : N}
    (hD : D ⊆ linearProfiles N X) : IsDictator F i ↔ ∀ P : {P // P ∈ D}, F P = P.1 i :=
  isDictator_iff_forall_eq hD

example [Finite N] {a b c : X} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {F : SocialWelfareFunction (linearProfiles N X)} (hPar : IsPareto F) (hIIA : IsIIA F) :
    IsDictatorial F :=
  isDictatorial_of_isPareto_of_isIIA hab hac hbc hPar hIIA

example [Finite N] {a b c : X} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {F : SocialWelfareFunction (linearProfiles N X)} :
    IsPareto F ∧ IsIIA F ↔ IsDictatorial F :=
  isPareto_and_isIIA_iff_isDictatorial hab hac hbc

example [Finite N] [Fintype X] (hX : 2 < Fintype.card X)
    {F : SocialWelfareFunction (linearProfiles N X)} (hPar : IsPareto F) (hIIA : IsIIA F) :
    IsDictatorial F :=
  isDictatorial_of_isPareto_of_isIIA_of_two_lt_card hX hPar hIIA

example {a b c : X} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ P ∈ linearProfiles (Fin 3) X, ¬ majority P a b ∧ ¬ majority P b c ∧ ¬ majority P c a :=
  exists_mem_linearProfiles_majority_cycle hab hac hbc

example {a b c : X} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ P ∈ linearProfiles (Fin 3) X, ¬ IsTrans X (majority P) :=
  exists_mem_linearProfiles_not_isTrans_majority hab hac hbc

example [Fintype N] {a b : X} (hab : a ≠ b) (hX : ∀ z, z = a ∨ z = b)
    {F : SocialWelfareFunction (linearProfiles N X)} (hA : IsAnonymous F) (hN : IsNeutral F)
    (hR : IsPositivelyResponsive F) (P : {P // P ∈ linearProfiles N X}) (x y : X) :
    x ≼[F P] y ↔ majority P.1 x y :=
  le_iff_majority_of_isAnonymous_of_isNeutral_of_isPositivelyResponsive hab hX hA hN hR P x y

example [Fintype N] {a b : X} (hab : a ≠ b) (hX : ∀ z, z = a ∨ z = b)
    {F : SocialWelfareFunction (linearProfiles N X)} :
    IsAnonymous F ∧ IsNeutral F ∧ IsPositivelyResponsive F ↔
      ∀ (P : {P // P ∈ linearProfiles N X}) (x y : X), x ≼[F P] y ↔ majority P.1 x y :=
  isAnonymous_and_isNeutral_and_isPositivelyResponsive_iff_le_iff_majority hab hX

example [Finite N] {a b c : X} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {F : SocialWelfareFunction (Set.univ : Set (Profile N fun _ => X))}
    (hPar : IsPareto F) (hIIA : IsIIA F) : IsDictatorial F :=
  isDictatorial_of_isPareto_of_isIIA_univ hab hac hbc hPar hIIA

private noncomputable def ordinalRank (R : CompletePreference (Fin 3)) : Fin 3 → ℕ :=
  Classical.choose R.exists_isRepresentedBy_nat

private theorem ordinalRank_le (R : CompletePreference (Fin 3)) (x y : Fin 3) :
    ordinalRank R x ≤ ordinalRank R y ↔ x ≼[R] y :=
  (Classical.choose_spec R.exists_isRepresentedBy_nat x y).symm

private theorem ordinalRank_lt (R : CompletePreference (Fin 3)) (x y : Fin 3) :
    ordinalRank R x < ordinalRank R y ↔ x ≺[R] y := by
  rw [lt_iff_le_not_ge, ordinalRank_le, ordinalRank_le]
  rfl

private noncomputable def serialRule :
    SocialWelfareFunction (Set.univ : Set (Profile (Fin 2) fun _ => Fin 3)) :=
  fun P => CompletePreference.ofUtility fun x =>
    toLex (ordinalRank (P.1 0) x, ordinalRank (P.1 1) x)

/-- Agent 0 is a dictator, and agent 1 resolves one of agent 0's ties. -/
example : IsDictator serialRule 0 ∧
    ∃ (P : {P : Profile (Fin 2) fun _ => Fin 3 //
      P ∈ (Set.univ : Set (Profile (Fin 2) fun _ => Fin 3))}),
      (0 : Fin 3) ~[P.1 0] 1 ∧ (0 : Fin 3) ≺[serialRule P] 1 := by
  constructor
  · intro P x y hxy
    apply (Preference.ofUtility_lt_iff
      (fun z => toLex (ordinalRank (P.1 0) z, ordinalRank (P.1 1) z)) x y).2
    exact Prod.Lex.toLex_lt_toLex.2 (Or.inl ((ordinalRank_lt _ x y).2 hxy))
  · let P : Profile (Fin 2) fun _ => Fin 3 :=
      Profile.ofUtility fun i x => if i = 0 then (0 : ℕ) else x.val
    have htie : (0 : Fin 3) ~[P 0] 1 := by simp [P]
    have hlt : (0 : Fin 3) ≺[P 1] 1 := by simp [P]
    refine ⟨⟨P, Set.mem_univ _⟩, htie, ?_⟩
    apply (Preference.ofUtility_lt_iff
      (fun z => toLex (ordinalRank (P 0) z, ordinalRank (P 1) z)) 0 1).2
    exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨
      le_antisymm ((ordinalRank_le _ _ _).2 htie.1) ((ordinalRank_le _ _ _).2 htie.2),
      (ordinalRank_lt _ _ _).2 hlt⟩)

end MathEconLib.SocialChoice.Tests
