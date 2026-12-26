/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.SocialChoice.TripleRich
public import MathEconLib.SocialChoice.ArrowAxioms

/-!
# Profiles with a specified set of strict voters

`mixedProfiles strict X` requires a linear preference for each voter in `strict` and
allows ties for every other voter. These domains are triple-rich for every set of voters.
Increasing the set of strict voters shrinks the domain.
-/

@[expose] public section

namespace MathEconLib.SocialChoice

open MathEconLib.Preferences

universe u v

variable {N : Type u} {X : Type v}

/-- Voters in `strict` must have linear preferences; all other voters may be indifferent. -/
def mixedProfiles (strict : Set N) (X : Type v) : Set (Profile N fun _ => X) :=
  {P | ∀ i ∈ strict, Std.Antisymm (P i).le}

@[simp]
theorem mem_mixedProfiles {strict : Set N} {P : Profile N fun _ => X} :
    P ∈ mixedProfiles strict X ↔ ∀ i ∈ strict, Std.Antisymm (P i).le := Iff.rfl

/-- With no strict voters, all complete preference profiles are admissible. -/
@[simp]
theorem mixedProfiles_empty : mixedProfiles (∅ : Set N) X = Set.univ := by
  ext P
  simp [mixedProfiles]

/-- Requiring every voter to be strict gives precisely the linear-profile domain. -/
@[simp]
theorem mixedProfiles_univ : mixedProfiles (Set.univ : Set N) X = linearProfiles N X := by
  ext P
  simp [mixedProfiles, linearProfiles]

/-- A linear profile is admissible for any specification of the strict voters. -/
theorem linearProfiles_subset_mixedProfiles (strict : Set N) :
    linearProfiles N X ⊆ mixedProfiles strict X :=
  fun _ hP i _ => hP i

/-- More strict voters impose more restrictions on admissible profiles. -/
theorem mixedProfiles_antitone : Antitone (fun strict : Set N => mixedProfiles strict X) :=
  fun _ _ h _ hP i hi => hP i (h hi)

/-- Mixed domains realize every strict triple and every first-pair tie pattern they admit. -/
instance tripleRich_mixedProfiles (strict : Set N) : TripleRich (mixedProfiles strict X) where
  realize {x y z} hxy hxz hyz u v w h huv hwv := by
    classical
    have hne : ∀ i : strict, u i ≠ v i := by
      rcases h with h | ⟨P, hP, hp⟩
      · exact fun i => h i
      · intro i he
        exact hxy ((hP i i.2).antisymm x y
          ((hp i).1.mpr he.le) ((hp i).2.mpr he.ge))
    have hAll : (∀ i, u i ≠ v i) ∨
        ∃ P ∈ (Set.univ : Set (Profile N fun _ => X)), RanksPair P x y u v := by
      rcases h with h | ⟨P, _, hp⟩
      · exact Or.inl h
      · exact Or.inr ⟨P, Set.mem_univ _, hp⟩
    obtain ⟨Q, _, hQxy, hQxz, hQzy⟩ :=
      TripleRich.realize (D := (Set.univ : Set (Profile N fun _ => X)))
        hxy hxz hyz u v w hAll huv hwv
    obtain ⟨R, hR, hRxy, hRxz, hRzy⟩ :=
      TripleRich.realize (D := linearProfiles strict X) hxy hxz hyz
        (fun i => u i) (fun i => v i) (fun i => w i)
        (Or.inl hne) (fun i => huv i) (fun i => hwv i)
    let P : Profile N fun _ => X := fun i => if hi : i ∈ strict then R ⟨i, hi⟩ else Q i
    have hP : P ∈ mixedProfiles strict X := by
      intro i hi
      simpa only [P, dite_eq_left hi] using hR ⟨i, hi⟩
    refine ⟨P, hP, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i ∈ strict
      · simpa only [P, dite_eq_left hi] using hRxy ⟨i, hi⟩
      · simpa only [P, dite_eq_right hi] using hQxy i
    · intro i
      by_cases hi : i ∈ strict
      · simpa only [P, dite_eq_left hi] using hRxz ⟨i, hi⟩
      · simpa only [P, dite_eq_right hi] using hQxz i
    · intro i
      by_cases hi : i ∈ strict
      · simpa only [P, dite_eq_left hi] using hRzy ⟨i, hi⟩
      · simpa only [P, dite_eq_right hi] using hQzy i

/-- Raising an alternative to the top preserves every specified voter's strictness. -/
theorem raiseToTop_mem_mixedProfiles {strict : Set N} {P : Profile N fun _ => X}
    (hP : P ∈ mixedProfiles strict X) (x : X) :
    (fun i => raiseToTop (P i) x) ∈ mixedProfiles strict X := by
  have hStrict : (fun i : strict => P i) ∈ linearProfiles strict X :=
    fun i => hP i i.2
  exact fun i hi => raiseToTop_linear (fun i : strict => P i) hStrict x ⟨i, hi⟩

/-- Mixed domains admit top-raising for every specification of strict voters. -/
instance topRaisingRich_mixedProfiles (strict : Set N) :
    TopRaisingRich (mixedProfiles strict X) where
  raise P x := ⟨⟨fun i => raiseToTop (P.1 i) x, raiseToTop_mem_mixedProfiles P.2 x⟩,
    raisesAlternative_raiseToTop P.1 x, fun i y => raiseToTop_strict (P.1 i) x y⟩

end MathEconLib.SocialChoice
