/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

import MathEconLib

/-!
# Public API for preservation across doctor profiles

The tests distinguish one completion per profile from a single completion for all
profiles. They check transfer without IRC, feasibility restricted to full menus,
the smaller pair-menu test and the precise IRC conditions. The fixed-profile
tests separate the general cutoff criterion from the finite meet criterion.
-/

open MathEconLib.Choice MathEconLib.Matching

-- Transfer uses neither finiteness nor IRC, even with several buyers.
example {B S X : Type*} (M : Market B S X) (D : B → ChoiceFunction X)
    (hComp : ∀ b, (M.choiceB b).IsCompletionOf M.seller (D b))
    (hSub : ∀ b, (D b).Substitutable) (hUnit : M.SellersUnitDemand)
    (hS : ∀ s, (M.choiceS s).Substitutable) {A : Set X}
    (hA : (M.withBuyerCompletions D hComp hSub).Stable A) : M.Stable A :=
  M.stable_of_withBuyerCompletions D hComp hSub hUnit hS hA

-- Feasibility of this outcome replaces unit demand of the sellers.
example {B S X : Type*} (M : Market B S X) (D : B → ChoiceFunction X)
    (hComp : ∀ b, (M.choiceB b).IsCompletionOf M.seller (D b))
    (hSub : ∀ b, (D b).Substitutable) (hS : ∀ s, (M.choiceS s).Substitutable)
    {A : Set X} (hf : M.ManyToOneFeasible A)
    (hA : (M.withBuyerCompletions D hComp hSub).Stable A) : M.Stable A :=
  M.stable_of_withBuyerCompletions_of_feasible D hComp hSub hS hf hA

variable {X S : Type*} {seller : X → S} {R : ChoiceFunction S} {C : ChoiceFunction X}
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hFeas : ∀ Y, RepresentsFinalRoster seller R Y → Set.InjOn seller (C Y))
    (hRSub : R.Substitutable) (hRIRC : R.Consistent) (hCIRC : C.Consistent)
    (hFullIRC : FullMenuIRC seller R C)

section Roster

variable [∀ i, LinearOrder {x : X // seller x = i}]

-- Coverage is required only for menus with at most one term per doctor.
example {D : ChoiceFunction X} (Y : Set X)
    (hCover : ∀ Z, Set.InjOn seller Z → RepresentsFinalRoster seller R Z →
      R (Set.range seller) ⊆ seller '' C Z)
    (hAgree : ∀ Z, RepresentsFinalRoster seller R Z → D Z = C Z) :
    (rosterMarket seller C).Stable Y ↔ (rosterMarket seller D).Stable Y :=
  rosterMarket_stable_iff_of_agree_on_full hCover hAgree

example {W : Set S} (hW : W ⊆ Set.range seller)
    (hExact : ∀ Y, Set.InjOn seller Y → W ⊆ seller '' Y → seller '' C Y = W)
    {A : Set X} (hA : (rosterMarket seller C).Stable A) : seller '' A = W :=
  rosterMarket_image_eq_of_stable seller hW hExact hA

-- Neither improvement-menu test requires a finite type.
example {W : Set S} (A : RosterAssignment seller W) (hf : ∀ Y, Set.InjOn seller (C Y))
    (h : C.Consistent) :
    (rosterMarket seller C).Stable A.terms ↔ C A.improvementMenu = A.terms :=
  rosterMarket_stable_terms_iff seller hf h A

example {W : Set S} (A : RosterAssignment seller W) (hs : C.Substitutable) (h : C.Consistent) :
    (rosterMarket seller C).Stable A.terms ↔ C A.improvementMenu = A.terms :=
  rosterMarket_stable_terms_iff_of_substitutable seller hs h A

-- Only newly chosen terms from this assignment's improvement menu need be feasible.
example {W : Set S} (A : RosterAssignment seller W) (h : C.Consistent)
    (hf : Set.InjOn seller (C A.improvementMenu \ A.terms)) :
    (rosterMarket seller C).Stable A.terms ↔ C A.improvementMenu = A.terms :=
  rosterMarket_stable_terms_iff_of_feasible_new seller h A hf

-- Even the staffing identity is unnecessary here.
example {W : Set S} (A : RosterAssignment seller W) :
    (∀ D, C.IsCompletionOf seller D → (rosterMarket seller D).Stable A.terms) ↔
      (rosterMarket seller C).Stable A.terms ∧ A.IsFavourite :=
  rosterMarket_stable_under_all_completions_iff_of_assignment seller A

-- Neither a total payoff order nor global feasibility is needed.
section Payoffs

variable {P : Type*} [AddCommMonoid P] [PartialOrder P] [IsOrderedCancelAddMonoid P]

example {W : Set S} (h : C.Consistent) (u : RosterAssignment seller W → P)
    (hs : ∀ A B, u A + u B ≤ u (A ⊔ B) + u (A ⊓ B))
    (hm : ∀ A, ∃ Q, A ≤ Q ∧ C A.improvementMenu = Q.terms ∧
      ∀ B, A ≤ B → B ≠ Q → u B < u Q) :
    InfClosed {A : RosterAssignment seller W | (rosterMarket seller C).Stable A.terms} :=
  rosterMarket_infClosed_stable_of_supermodular seller h u hs hm

include hRoster hRSub hRIRC in
example [Finite X] (h : C.Consistent) (u : RosterAssignment seller (R (Set.range seller)) → P)
    (hs : ∀ A B, u A + u B ≤ u (A ⊔ B) + u (A ⊓ B))
    (hm : ∀ A, ∃ Q, A ≤ Q ∧ C A.improvementMenu = Q.terms ∧
      ∀ B, A ≤ B → B ≠ Q → u B < u Q) :
    ∃ D, C.IsCompletionOf seller D ∧ D.Substitutable ∧ D.Consistent ∧
      {A | (rosterMarket seller D).Stable A} = {A | (rosterMarket seller C).Stable A} :=
  roster_exact_whole_stable_set_of_supermodular seller hRoster hRSub hRIRC h u hs hm

end Payoffs

-- The improvement interval is necessary even without finiteness or any IRC.
include hRoster in
example {D : ChoiceFunction X} (hComp : C.IsCompletionOf seller D) (hD : D.Substitutable)
    {A : RosterAssignment seller (R (Set.range seller))}
    (hA : (rosterMarket seller D).Stable A.terms) :
    A.FixedOnImprovements C :=
  rosterMarket_fixedOnImprovements_of_stable_completion hRoster hComp hD hA

-- No staffing axiom is needed on the entire improvement menu.
example {T : Set (RosterAssignment seller (R (Set.range seller)))}
    {A : RosterAssignment seller (R (Set.range seller))} (hA : A ∈ T) :
    rosterCompletion seller R T A.improvementMenu = A.terms :=
  rosterCompletion_eq_terms_on_improvementMenu hA

-- The target family may be finite even if the contract type is infinite.
example {W : Set S} {T : Set (RosterAssignment seller W)} (hf : T.Finite) :
    RosterAssignment.HasCutoffs T ↔ InfClosed T :=
  RosterAssignment.hasCutoffs_iff_infClosed_of_finite hf

-- The interval and cutoff criterion also covers infinite families.
include hRoster hRSub hRIRC in
example (T : Set (RosterAssignment seller (R (Set.range seller)))) :
    (∃ D, C.IsCompletionOf seller D ∧ D.Substitutable ∧ D.Consistent ∧
      {A | (rosterMarket seller D).Stable A} = RosterAssignment.terms '' T) ↔
    (∀ A ∈ T, A.FixedOnImprovements C) ∧
      (∀ A : RosterAssignment seller (R (Set.range seller)), A.IsFavourite → A ∈ T) ∧
      RosterAssignment.HasCutoffs T :=
  roster_attainable_stable_sets_iff_hasCutoffs hRoster hRSub hRIRC T

-- If no favourite exists, even the empty stable set is attainable.
include hRoster hRSub hRIRC in
example (h : ∀ A : RosterAssignment seller (R (Set.range seller)), ¬ A.IsFavourite) :
    ∃ D, C.IsCompletionOf seller D ∧ D.Substitutable ∧ D.Consistent ∧
      {A | (rosterMarket seller D).Stable A} = ∅ := by
  have he := (roster_attainable_stable_sets_iff_hasCutoffs hRoster hRSub hRIRC ∅).mpr
    ⟨fun _ ha ↦ False.elim ha, fun A ht ↦ (h A ht).elim, by
      rintro Y ⟨A, ha, _⟩
      exact False.elim ha⟩
  simpa only [Set.image_empty] using he

-- No original hospital IRC or feasibility hypothesis is in scope.
include hRoster hRSub hRIRC in
example [Finite X] (T : Set (RosterAssignment seller (R (Set.range seller)))) :
    (∃ D, C.IsCompletionOf seller D ∧ D.Substitutable ∧ D.Consistent ∧
      {A | (rosterMarket seller D).Stable A} = RosterAssignment.terms '' T) ↔
    (∀ A ∈ T, A.FixedOnImprovements C) ∧
      RosterAssignment.favourite (R.choose_subset (Set.range seller)) ∈ T ∧ InfClosed T :=
  roster_attainable_stable_sets_iff_fixedOnImprovements hRoster hRSub hRIRC T

include hRoster hRSub hRIRC in
example [Finite X] :
    (∃ D, C.IsCompletionOf seller D ∧ D.Substitutable ∧ D.Consistent ∧
      {A | (rosterMarket seller D).Stable A} = {A | (rosterMarket seller C).Stable A}) ↔
    (∀ A : RosterAssignment seller (R (Set.range seller)),
      (rosterMarket seller C).Stable A.terms → A.FixedOnImprovements C) ∧
    InfClosed {A : RosterAssignment seller (R (Set.range seller)) |
      (rosterMarket seller C).Stable A.terms} :=
  roster_exact_whole_stable_set_iff_fixedOnImprovements hRoster hRSub hRIRC

-- Full-menu IRC suffices to replace a preserving rule by an exact IRC witness.
include hRoster hRSub hRIRC hFullIRC in
example :
    (∃ D, C.IsCompletionOf seller D ∧ D.Substitutable ∧
      ∀ A, (rosterMarket seller C).Stable A → (rosterMarket seller D).Stable A) ↔
    (∃ D, C.IsCompletionOf seller D ∧ D.Substitutable ∧ D.Consistent ∧
      {A | (rosterMarket seller D).Stable A} = {A | (rosterMarket seller C).Stable A}) :=
  roster_preserves_whole_stable_set_iff_exact hRoster hRSub hRIRC hFullIRC

-- No staffing substitutability, hospital IRC or regularity of D is assumed.
include hRoster hRIRC

example {D : ChoiceFunction X} (hComp : C.IsCompletionOf seller D) {Y : Set X}
    (hY : (rosterMarket seller D).Stable Y) :
    ∃ A : RosterAssignment seller (R (Set.range seller)), A.terms = Y :=
  exists_rosterAssignment_of_stable seller hRoster hRIRC hComp hY

example (Y : Set X) :
    (∀ D, C.IsCompletionOf seller D → (rosterMarket seller D).Stable Y) ↔
      ∃ A : RosterAssignment seller (R (Set.range seller)), A.terms = Y ∧ A.IsFavourite :=
  rosterMarket_stable_under_all_completions_iff seller hRoster hRIRC

variable [Finite X]

example (Y : Set X) :
    (∀ D, C.IsCompletionOf seller D → (rosterMarket seller D).Stable Y) ↔
      Y = (RosterAssignment.favourite (R.choose_subset (Set.range seller))).terms :=
  rosterMarket_stable_under_all_completions_iff_eq_favourite seller hRoster hRIRC

example {D : ChoiceFunction X} (hComp : C.IsCompletionOf seller D) :
    (rosterMarket seller D).Stable
      (RosterAssignment.favourite (R.choose_subset (Set.range seller))).terms :=
  rosterMarket_favourite_stable seller hRoster hRIRC hComp

example : (rosterMarket seller C).Stable
    (RosterAssignment.favourite (R.choose_subset (Set.range seller))).terms :=
  rosterMarket_favourite_stable_original seller hRoster hRIRC

end Roster

-- One doctor ranks smaller natural numbers higher. The family of all
-- assignments contains the favourite and is closed under binary meets.
-- The full menu has no least assignment, since n + 1 is always worse than n.
example :
    ∃ T : Set (RosterAssignment (fun _ : ℕᵒᵈ ↦ ()) Set.univ),
      InfClosed T ∧ (∃ A ∈ T, A.IsFavourite) ∧ ¬ RosterAssignment.HasCutoffs T := by
  let assign (n : ℕ) : RosterAssignment (fun _ : ℕᵒᵈ ↦ ()) Set.univ :=
    fun _ ↦ ⟨OrderDual.toDual n, Subsingleton.elim _ _⟩
  refine ⟨Set.univ, fun _ _ _ _ ↦ Set.mem_univ _, ⟨assign 0, Set.mem_univ _, ?_⟩, ?_⟩
  · intro i x
    exact Nat.zero_le (OrderDual.ofDual x.1)
  · intro h
    obtain ⟨K, _, _, least⟩ :=
      h (Y := Set.univ) ⟨assign 0, Set.mem_univ _, Set.subset_univ _⟩
    let i : (Set.univ : Set Unit) := ⟨(), Set.mem_univ _⟩
    let n := OrderDual.ofDual (K i).1
    exact Nat.not_succ_le_self n (least (assign (n + 1)) (Set.mem_univ _) (Set.subset_univ _) i)

include hRoster in
example : C.SubstitutablyCompletable seller ↔
    ∀ ⦃I J : Set S⦄, I ⊆ J → J ⊆ Set.range seller → R J ∩ I ⊆ R I :=
  substitutablyCompletable_iff_roster_contraction hRoster

include hRoster in
example : (uniformRosterCompletion seller R C).Substitutable ↔
    C.SubstitutablyCompletable seller ∧ FullRosterContraction seller R C :=
  uniformRosterCompletion_substitutable_iff hRoster

-- To exclude a double hire we need only the upper bound on who is hired.
example (hW : ∀ Y, RepresentsFinalRoster seller R Y → seller '' C Y ⊆ R (Set.range seller))
    (hp : FeasibleOnPairMenus seller R C) (h : FullRosterContraction seller R C) :
    ∀ Y, RepresentsFinalRoster seller R Y → Set.InjOn seller (C Y) :=
  h.feasible hW hp

-- Neither implication assumes anything about hiring on partial menus.
example (hW : ∀ Y, RepresentsFinalRoster seller R Y → seller '' C Y = R (Set.range seller)) :
    FullRosterContraction seller R C ∧ FeasibleOnPairMenus seller R C ↔
      FullMenuIRC seller R C ∧ OwnTermsDetermineChoice seller R C :=
  contraction_and_pairMenus_iff_fullMenuIRC_and_ownTerms hW

include hRoster hCIRC in
example (hp : FeasibleOnPairMenus seller R C) :
    FullRosterContraction seller R C ↔ OwnTermsDetermineChoice seller R C :=
  fullRosterContraction_iff_ownTermsDetermineChoice hRoster hp hCIRC

include hRoster hRSub in
example : FullRosterContraction seller R C ↔
    ∃ D : ChoiceFunction X, C.IsCompletionOf seller D ∧ D.Substitutable ∧
      ∀ Y, RepresentsFinalRoster seller R Y → D Y = C Y :=
  fullRosterContraction_iff_exists_agreeing_completion hRoster hRSub

-- The completion can be chosen after observing the profile. Only inclusion is required.
example : HasProfilewiseRosterPreservation seller C ↔
    ∀ p : ∀ i, LinearOrder {x : X // seller x = i}, letI := p
      ∃ D : ChoiceFunction X, C.IsCompletionOf seller D ∧ D.Substitutable ∧
        ∀ Y : Set X, (rosterMarket seller C).Stable Y → (rosterMarket seller D).Stable Y :=
  Iff.rfl

-- Even on an infinite contract type, a substitutable completion adds no stable outcome.
example {D : ChoiceFunction X} [∀ i, LinearOrder {x : X // seller x = i}]
    (hComp : C.IsCompletionOf seller D) (hD : D.Substitutable)
    {A : Set X} (hA : (rosterMarket seller D).Stable A) : (rosterMarket seller C).Stable A :=
  rosterMarket_stable_of_substitutable_completion hComp hD hA

example {D : ChoiceFunction X} : PreservesRosterStability seller C D ↔
    ∀ p : ∀ i, LinearOrder {x : X // seller x = i}, letI := p
      ∀ A : Set X, (rosterMarket seller C).Stable A → (rosterMarket seller D).Stable A :=
  Iff.rfl

example {D : ChoiceFunction X} [∀ i, LinearOrder {x : X // seller x = i}]
    (hComp : C.IsCompletionOf seller D) (hD : D.Substitutable)
    (h : PreservesRosterStability seller C D) (A : Set X) :
    (rosterMarket seller C).Stable A ↔ (rosterMarket seller D).Stable A :=
  h.stable_iff hComp hD

-- Agreement and the upper bound can be compared before introducing rankings.
include hRoster hFeas in
example {D : ChoiceFunction X} (hComp : C.IsCompletionOf seller D) (hD : D.Substitutable) :
    D ≤ uniformRosterCompletion seller R C ↔
      ∀ Y, RepresentsFinalRoster seller R Y → D Y = C Y :=
  le_uniformRosterCompletion_iff_agree_on_full hRoster hFeas hComp hD

-- All preservation statements work with arbitrary contract types.
include hCIRC in
example [∀ i, LinearOrder {x : X // seller x = i}]
    (hf : Set.InjOn seller (C Set.univ)) :
    (rosterMarket seller C).Stable (C Set.univ) :=
  rosterMarket_stable_choice_univ hf hCIRC

-- The strong converse uses exact hiring on full menus only.
include hFeas hFullIRC in
example (hW : ∀ Y, RepresentsFinalRoster seller R Y → seller '' C Y = R (Set.range seller))
    (h : HasProfilewiseRosterPreservation seller C) : FullRosterContraction seller R C :=
  fullRosterContraction_of_profilewise_preservation hW hFeas hFullIRC h

include hRoster hFeas hFullIRC in
example : HasProfilewiseRosterPreservation seller C ↔
    C.SubstitutablyCompletable seller ∧ FullRosterContraction seller R C :=
  profilewise_preservation_iff_completable_and_contraction
    hRoster hFeas hFullIRC

include hRoster hFeas hFullIRC in
example : HasProfilewiseRosterPreservation seller C ↔
    (uniformRosterCompletion seller R C).Substitutable :=
  profilewise_preservation_iff_uniformRosterCompletion_substitutable hRoster hFeas hFullIRC

include hRoster hFeas hRSub hFullIRC in
example : FullRosterContraction seller R C ↔ HasProfilewiseRosterPreservation seller C :=
  fullRosterContraction_iff_profilewise_preservation hRoster hFeas hRSub hFullIRC

-- Only represented doctors matter for staffing IRC and substitutability.
include hRoster in
example (hp : FeasibleOnPairMenus seller R C) (hComp : C.SubstitutablyCompletable seller)
    (hR : StaffingIRCOnRange seller R) (h : FullRosterContraction seller R C) :
    ∃ D : ChoiceFunction X, C.IsCompletionOf seller D ∧ D.Substitutable ∧ D.Consistent ∧
      ∀ p : ∀ i, LinearOrder {x : X // seller x = i}, letI := p
        ∀ Y : Set X, (rosterMarket seller C).Stable Y ↔ (rosterMarket seller D).Stable Y :=
  exists_uniform_completion_of_fullRosterContraction hRoster hp hComp hR h

include hRoster hFeas hCIRC in
example : HasProfilewiseRosterPreservation seller C ↔
    ∃ D : ChoiceFunction X, C.IsCompletionOf seller D ∧ D.Substitutable ∧ D.Consistent ∧
      ∀ p : ∀ i, LinearOrder {x : X // seller x = i}, letI := p
        ∀ Y : Set X, (rosterMarket seller C).Stable Y ↔ (rosterMarket seller D).Stable Y :=
  profilewise_preservation_iff_uniform_preservation hRoster hFeas hCIRC

include hRoster hRIRC in
example [∀ i, LinearOrder {x : X // seller x = i}] (Y : Set X) :
    (rosterMarket seller (uniformRosterCompletion seller R C)).Stable Y ↔
      (rosterMarket seller C).Stable Y :=
  rosterMarket_stable_uniformRosterCompletion_iff hRoster hRIRC

include hRoster hFeas hFullIRC in
example :
    IsGreatest {D | C.IsCompletionOf seller D ∧ D.Substitutable ∧
      PreservesRosterStability seller C D} (uniformRosterCompletion seller R C) ↔
        HasProfilewiseRosterPreservation seller C :=
  isGreatest_uniformRosterCompletion_iff_profilewise_preservation hRoster hFeas hFullIRC

-- The three comparison classes impose different restrictions on competitors.
example : IsGreatest {D | C.IsCompletionOf seller D}
    (ChoiceFunction.unrestrictedCompletion seller C) :=
  ChoiceFunction.isGreatest_unrestrictedCompletion seller C

include hRoster in
example (h : C.SubstitutablyCompletable seller) :
    ChoiceFunction.substituteEnvelope seller C = allRosterTerms seller R :=
  substituteEnvelope_eq_allRosterTerms hRoster h

include hRoster in
example : (uniformRosterCompletion seller R C).Consistent ↔
    StaffingIRCOnRange seller R ∧ FullMenuIRC seller R C :=
  uniformRosterCompletion_consistent_iff hRoster

-- The gap between ordinary and IRC preservation is staffing IRC on the range.
include hRoster hFeas hFullIRC in
example :
    (∃ D, C.IsCompletionOf seller D ∧ D.Substitutable ∧ D.Consistent ∧
      ∀ p : ∀ i, LinearOrder {x : X // seller x = i}, letI := p
        ∀ Y : Set X, (rosterMarket seller C).Stable Y ↔ (rosterMarket seller D).Stable Y) ↔
      HasProfilewiseRosterPreservation seller C ∧ StaffingIRCOnRange seller R :=
  uniform_preservation_with_irc_iff hRoster hFeas hFullIRC

include hRoster hFeas hFullIRC in
example : HasProfilewiseRosterPreservation seller C ↔
    ∃ D, C.IsCompletionOf seller D ∧ D.Substitutable ∧ PreservesRosterStability seller C D :=
  profilewise_preservation_iff_uniform_of_fullMenuIRC hRoster hFeas hFullIRC

-- Full-menu agreement does not require a staffing identity on partial menus.
example (hW : ∀ Y, RepresentsFinalRoster seller R Y → seller '' C Y = R (Set.range seller))
    (hf : FeasibleOnPairMenus seller R C) {D : ChoiceFunction X}
    (hComp : C.IsCompletionOf seller D) (hD : D.Substitutable) :
    PreservesRosterStability seller C D ↔
      ∀ Y, RepresentsFinalRoster seller R Y → D Y = C Y :=
  preservesRosterStability_iff_agree_of_pairMenus hW hf hComp hD

-- No general full-menu feasibility assumption occurs in these fixed-rule tests.
include hRoster in
example (hW : ∀ Y, RepresentsFinalRoster seller R Y → seller '' C Y = R (Set.range seller))
    (hf : FeasibleOnPairMenus seller R C) {D : ChoiceFunction X}
    (hComp : C.IsCompletionOf seller D) (hD : D.Substitutable) :
    PreservesRosterStability seller C D ↔ D ≤ uniformRosterCompletion seller R C :=
  preservesRosterStability_iff_le_of_pairMenus hRoster hW hf hComp hD

include hRoster in
example (hW : ∀ Y, RepresentsFinalRoster seller R Y → seller '' C Y = R (Set.range seller))
    (hf : FeasibleOnPairMenus seller R C) :
    (∃ D, C.IsCompletionOf seller D ∧ D.Substitutable ∧ PreservesRosterStability seller C D) ↔
      (uniformRosterCompletion seller R C).Substitutable :=
  uniform_preservation_iff_uniformRosterCompletion_substitutable hRoster hW hf

-- No exact staffing assumption is needed to identify the extra cost of IRC.
include hRoster in
example (hf : FeasibleOnPairMenus seller R C) :
    (∃ D, C.IsCompletionOf seller D ∧ D.Substitutable ∧ D.Consistent ∧
      PreservesRosterStability seller C D) ↔
    (∃ D, C.IsCompletionOf seller D ∧ D.Substitutable ∧ PreservesRosterStability seller C D) ∧
      StaffingIRCOnRange seller R :=
  uniform_preservation_with_irc_iff_of_pairMenus hRoster hf

-- Neither hospital rule needs IRC for the fixed-rule tests.
include hRoster hFeas hRIRC in
example {D : ChoiceFunction X} (hComp : C.IsCompletionOf seller D) (hD : D.Substitutable) :
    PreservesRosterStability seller C D ↔
      ∀ Y, RepresentsFinalRoster seller R Y → D Y = C Y :=
  preservesRosterStability_iff_agree_on_full hRoster hFeas hRIRC hComp hD

include hRoster hFeas hRIRC in
example {D : ChoiceFunction X} (hComp : C.IsCompletionOf seller D) (hD : D.Substitutable) :
    PreservesRosterStability seller C D ↔ D ≤ uniformRosterCompletion seller R C :=
  preservesRosterStability_iff_le_uniformRosterCompletion hRoster hFeas hRIRC hComp hD

-- Membership and the pointwise upper bound hold for the same constructed completion.
include hRoster hRIRC hRSub in
example (hp : FeasibleOnPairMenus seller R C) (h : FullRosterContraction seller R C) :
    IsGreatest {D | C.IsCompletionOf seller D ∧ D.Substitutable ∧
      PreservesRosterStability seller C D} (uniformRosterCompletion seller R C) :=
  isGreatest_uniformRosterCompletion hRoster hp hRSub hRIRC h
