/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

import MathEconLib.SocialChoice

/-!
# Public-import tests for limited-consideration Arrow results
-/

set_option linter.privateModule false
namespace MathEconLib.SocialChoice.Tests

open MathEconLib.Preferences

variable {N X : Type*} {a b c : X}

example (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ ∃ F : {P // P ∈ boundedConsiderationProfiles N X 2} → CompletePreference X,
      IsIncompletePareto (ofCompleteRule F) ∧ IsIncompleteIIA (ofCompleteRule F) :=
  not_exists_completeRule_boundedConsideration le_rfl hab hac hbc

example [Fintype X] {k : ℕ} (hk : 2 ≤ k) (hklt : k < Fintype.card X)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ ∃ F : {P // P ∈ exactCapacityLinearProfiles N X k} → CompletePreference X,
      IsIncompletePareto (ofCompleteRule F) ∧ IsIncompleteIIA (ofCompleteRule F) :=
  not_exists_completeRule_exactCapacityLinear hk hklt hab hac hbc

example (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ ∃ F : {P // P ∈ (Set.univ : Set (IncompleteProfile N X))} → CompletePreference X,
      IsIncompletePareto (ofCompleteRule F) ∧ IsIncompleteIIA (ofCompleteRule F) :=
  not_exists_completeRule_univ hab hac hbc

example [Nontrivial N] (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (F : IncompleteSocialWelfareFunction (boundedConsiderationProfiles N X 2))
    (hI : IsIncompleteIIA F) :
    ¬ IsInformedPareto F :=
  not_isInformedPareto_of_isIncompleteIIA
    (exactCapacityLinearProfiles_subset_boundedConsiderationProfiles 2) hab hac hbc hI

example [Fintype N] [Nontrivial N] [Nontrivial X] :
    ∃ F : IncompleteSocialWelfareFunction (boundedConsiderationProfiles N X 2),
      IsIncompleteAnonymous F ∧
      IsIncompleteNeutral F ∧
      IsIncompletePareto F ∧
      IsIncompleteIIA F ∧
      ¬ IsIncompleteDictatorial F ∧
      (∀ P x y, y ≺[F P] x ↔ Fintype.card N < 2 * (incompleteSupporters P.1 x y).card) :=
  exists_majority_incompleteRule_capacityTwo

example [Fintype N] {P : IncompleteProfile N X} (hP : P ∈ boundedConsiderationProfiles N X 2)
    {q : ℕ} (hq : Fintype.card N < 3 * q) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ¬ (quotaStrict P q a b ∧ quotaStrict P q b c ∧ quotaStrict P q c a) :=
  not_three_cycle_quotaStrict_of_capacity_two hP hq hab hbc hac

example [Fintype N] {q : ℕ} (hq : 0 < q) (E : Finset (X × X)) :
    (∃ P ∈ boundedConsiderationProfiles N X 2,
        ∀ u v, quotaStrict P q u v ↔ (u, v) ∈ E) ↔
      (∀ e ∈ E, e.1 ≠ e.2) ∧ q * E.card ≤ Fintype.card N :=
  exists_profile_quotaStrict_iff_of_capacity_two hq E

example [Fintype N] {q : ℕ} (hq : 0 < q) {r : ℕ} (hr : 2 ≤ r) (f : Fin r → X)
    (hf : Function.Injective f) :
    (∃ P ∈ boundedConsiderationProfiles N X 2,
        ∀ t : Fin r, quotaStrict P q (f t) (f ⟨(t.val + 1) % r, Nat.mod_lt _ (by omega)⟩)) ↔
      q * r ≤ Fintype.card N :=
  exists_simple_cycle_quotaStrict_iff_of_capacity_two hq hr f hf

example [Fintype N] {q : ℕ} (hq : 0 < q) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (∀ P ∈ boundedConsiderationProfiles N X 2,
        ∀ x y z : X,
          (x = y ∨ quotaStrict P q x y) →
          (y = z ∨ quotaStrict P q y z) →
          (x = z ∨ quotaStrict P q x z)) ↔
      Fintype.card N < 2 * q :=
  forall_transitive_quotaRefl_iff_of_capacity_two hq hab hac hbc

example [Nonempty N] [Nontrivial N] [Nontrivial X] {k : ℕ} (hk : 2 ≤ k) :
    ∃ F : IncompleteSocialWelfareFunction (boundedConsiderationProfiles N X k),
      IsIncompleteAnonymous F ∧
      IsIncompleteNeutral F ∧
      IsIncompletePareto F ∧
      IsIncompleteIIA F ∧
      ¬ IsIncompleteDictatorial F :=
  exists_unanimity_incompleteRule_boundedConsideration hk

end MathEconLib.SocialChoice.Tests
