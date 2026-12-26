/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

import MathEconLib.SocialChoice

/-!
# Regression tests for Arrow dispatch

Every invocation passes actual proofs. The result type is checked separately so that the
caller need not predict which conclusion is valid.
-/

set_option linter.privateModule false
namespace MathEconLib.SocialChoice.Tests
open MathEconLib.Preferences

variable {N X : Type*} {a b c : X} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
include hab hac hbc

section
variable [Finite N]

example {F : SocialWelfareFunction (linearProfiles N X)} (hP : IsPareto F) (hI : IsIIA F) :
    ∃ i, ∀ P, F P = P.1 i := by
  have answer := arrow hab hac hbc hP hI
  obtain ⟨i, hi⟩ := answer
  exact ⟨i, (isDictator_iff_forall_eq Set.Subset.rfl).mp hi⟩

example {F : SocialWelfareFunction (Set.univ : Set (Profile N fun _ => X))}
    (hP : IsPareto F) (hI : IsIIA F) : IsDictatorial F := by
  have answer := arrow hab hac hbc hP hI
  exact answer

variable {S : Set N} {F : SocialWelfareFunction (mixedProfiles S X)}

example (hP : IsPareto F) (hI : IsIIA F) : IsDictatorial F := by
  have answer := arrow hab hac hbc hP hI
  exact answer

example (hP : IsPareto F) (hC : IsBinaryChoiceIndependent F) : IsDictatorial F := by
  have answer := arrow hab hac hbc hP hC
  exact answer

example (hN : IsPairwiseNonimposed F) (hI : IsIIA F) :
    IsDictatorial F ∨ IsInverselyDictatorial F := by
  have answer := arrow hab hac hbc hN hI
  fail_if_success have : IsDictatorial F := answer
  exact answer

example (hW : IsWeaklyNonimposed F) (hI : IsIIA F) :
    IsUniversallyIndifferent F ∨ IsDictatorial F ∨ IsInverselyDictatorial F := by
  have answer := arrow hab hac hbc hW hI
  exact answer

example (hW : IsWeaklyNonimposed F) (hN : IsNonNull F) (hI : IsIIA F) :
    IsDictatorial F ∨ IsInverselyDictatorial F := by
  have answer := arrow hab hac hbc hW (And.intro hN hI)
  exact answer

example (hN : IsPairwiseNonimposed F) (hM : IsPositiveAssociation F) (hI : IsIIA F) :
    IsDictatorial F := by
  have answer := arrow hab hac hbc hN (And.intro hM hI)
  exact answer

example (hN : IsPairwiseNonimposed F) (hM : IsPairwisePositiveAssociation F) :
    IsDictatorial F := by
  have answer := arrow hab hac hbc hN hM
  exact answer

variable {G : SocialWelfareFunction (Set.univ : Set (Profile N fun _ => X))}

example (hS : IsStrongPareto G) (hI : IsIIA G) : IsSeriallyDictatorialWithTieBreak G := by
  have answer := arrow hab hac hbc hS hI
  exact answer

example (hS : IsStrongPareto G) (hT : PreservesUnanimousIndifference G) (hI : IsIIA G) :
    IsSeriallyDictatorial G := by
  have answer := arrow hab hac hbc hS (And.intro hT hI)
  exact answer

end

variable {D : Set (Profile N fun _ => X)} [TripleRich D] {F : SocialWelfareFunction D}

example (hP : IsPareto F) (hI : IsIIA F) :
    IsDictatorial F ↔ HasFiniteWinningSplit F a b := by
  have answer := arrow hab hac hbc hP hI
  exact answer

example [Infinite N] (hP : IsPareto F) (hI : IsIIA F) :
    IsDictatorial F ↔ HasFiniteWinningSplit F a b := by
  have answer := arrow hab hac hbc hP hI
  exact answer

example (hP : IsPareto F) (hI : IsIIA F) (hw : HasFiniteWinningSplit F a b) :
    IsDictatorial F := by
  have answer := arrow hab hac hbc hP (And.intro hI hw)
  exact answer

example (hP : IsPareto F) (hI : IsIIA F) : ∃! U : Ultrafilter N,
    PreservesStrict F (ultrafilterRule U D) ∧ IndependentOnTies F (ultrafilterRule U D) :=
  (isPareto_isIIA_iff_unique_ultrafilter_refinement hab hac hbc).mp ⟨hP, hI⟩

example [Finite N] (hP : IsPareto F) (hI : IsIIA F) :
    ∃ i, IsDictator F i ∧ IndependentOnTies F (fun P => P.1 i) :=
  (isPareto_isIIA_iff_dictator_with_independent_ties hab hac hbc).mp ⟨hP, hI⟩

example (S : Set N) :
    (∃ G : SocialWelfareFunction (mixedProfiles S X),
      IsPareto G ∧ IsIIA G ∧ ¬ IsDictatorial G) ↔ Infinite N :=
  exists_nondictatorial_iff_infinite _ hab hac hbc

omit hac hbc in
example (S : Set N) :
    (∃ G : SocialWelfareFunction (mixedProfiles S X),
      IsPareto G ∧ IsIIA G ∧ ¬ IsDictatorial G) ↔
      Nontrivial N ∧ (Infinite N ∨ ∀ z : X, z = a ∨ z = b) :=
  exists_nondictatorial_iff_infinite_or_binary hab (linearProfiles_subset_mixedProfiles S)

-- Requiring different voters to rank strictly gives genuinely incomparable domains.
omit hab hac hbc in
example :
    ¬ mixedProfiles ({true} : Set Bool) (Fin 3) ⊆ mixedProfiles {false} (Fin 3) ∧
    ¬ mixedProfiles ({false} : Set Bool) (Fin 3) ⊆ mixedProfiles {true} (Fin 3) := by
  have separate (i j : Bool) (hij : i ≠ j) :
      ¬ mixedProfiles ({i} : Set Bool) (Fin 3) ⊆ mixedProfiles {j} (Fin 3) := by
    let strict := CompletePreference.ofUtility (fun x : Fin 3 => x.val)
    let tied := CompletePreference.ofUtility (fun _ : Fin 3 => (0 : ℕ))
    let P : Profile Bool (fun _ => Fin 3) := fun k => if k = i then strict else tied
    have hs : Std.Antisymm strict.le :=
      ⟨fun x y hxy hyx => Fin.ext (Nat.le_antisymm hxy hyx)⟩
    have hP : P ∈ mixedProfiles ({i} : Set Bool) (Fin 3) := by
      intro k hk
      have hk' : k = i := hk
      subst k
      simpa [P] using hs
    intro hsub
    have ht : Std.Antisymm tied.le := by
      simpa [P, hij.symm] using hsub hP j (Set.mem_singleton j)
    exact (by decide : (0 : Fin 3) ≠ 1)
      (ht.antisymm 0 1 (Nat.le_refl 0) (Nat.le_refl 0))
  exact ⟨separate true false (by decide), separate false true (by decide)⟩

end MathEconLib.SocialChoice.Tests
