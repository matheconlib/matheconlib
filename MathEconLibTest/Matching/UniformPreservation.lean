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
profiles. They check transfer without IRC, feasibility restricted to covering menus,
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
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y))
    (hFeas : ∀ Y, Covers seller (R (Set.range seller)) Y → Set.InjOn seller (C Y))
    (hRSub : R.Substitutable) (hRIRC : R.Consistent) (hCIRC : C.Consistent)
    (hRestrictedIRC : C.ConsistentOn (Covers seller (R (Set.range seller))))

section Assignments

example : TermIndependentHiring seller C ↔
    ∃ T : ChoiceFunction S, ∀ Y, seller '' C Y = T (seller '' Y) :=
  termIndependentHiring_iff_exists_choice

include hHiring in
example {T : ChoiceFunction S} (hT : ∀ Y, seller '' C Y = T (seller '' Y))
    {I : Set S} (hI : I ⊆ Set.range seller) : R I = T I :=
  hiring_choice_unique_on_range hHiring hT hI

variable [∀ i, LinearOrder {x : X // seller x = i}]

-- Coverage is required only for menus with at most one term per doctor.
example {D : ChoiceFunction X} (Y : Set X)
    (hCover : ∀ Z, Set.InjOn seller Z → Covers seller (R (Set.range seller)) Z →
      R (Set.range seller) ⊆ seller '' C Z)
    (hAgree : ∀ Z, Covers seller (R (Set.range seller)) Z → D Z = C Z) :
    (singleHospitalMarket seller C).Stable Y ↔ (singleHospitalMarket seller D).Stable Y :=
  singleHospitalMarket_stable_iff_of_agree_on_covers hCover hAgree

example {W : Set S} (hW : W ⊆ Set.range seller)
    (hExact : ∀ Y, Set.InjOn seller Y → W ⊆ seller '' Y → seller '' C Y = W)
    {A : Set X} (hA : (singleHospitalMarket seller C).Stable A) : seller '' A = W :=
  singleHospitalMarket_image_eq_of_stable seller hW hExact hA

-- Neither improvement-menu test requires a finite type.
example {W : Set S} (A : ContractAssignment seller W) (hf : ∀ Y, Set.InjOn seller (C Y))
    (h : C.Consistent) :
    (singleHospitalMarket seller C).Stable A.terms ↔ C A.improvementMenu = A.terms :=
  singleHospitalMarket_stable_terms_iff seller hf h A

example {W : Set S} (A : ContractAssignment seller W) (hs : C.Substitutable) (h : C.Consistent) :
    (singleHospitalMarket seller C).Stable A.terms ↔ C A.improvementMenu = A.terms :=
  singleHospitalMarket_stable_terms_iff_of_substitutable seller hs h A

-- Only newly chosen terms from this assignment's improvement menu need be feasible.
example {W : Set S} (A : ContractAssignment seller W) (h : C.Consistent)
    (hf : Set.InjOn seller (C A.improvementMenu \ A.terms)) :
    (singleHospitalMarket seller C).Stable A.terms ↔ C A.improvementMenu = A.terms :=
  singleHospitalMarket_stable_terms_iff_of_feasible_new seller h A hf

-- Even the staffing identity is unnecessary here.
example {W : Set S} (A : ContractAssignment seller W) :
    (∀ D, C.IsCompletionOf seller D → (singleHospitalMarket seller D).Stable A.terms) ↔
      (singleHospitalMarket seller C).Stable A.terms ∧ IsTop A :=
  singleHospitalMarket_stable_under_all_completions_iff_of_assignment seller A

-- Neither a total payoff order nor global feasibility is needed.
section Payoffs

variable {P : Type*} [AddCommMonoid P] [PartialOrder P] [IsOrderedCancelAddMonoid P]

example {W : Set S} (h : C.Consistent) (u : ContractAssignment seller W → P)
    (hs : ∀ A B, u A + u B ≤ u (A ⊔ B) + u (A ⊓ B))
    (hm : ∀ A, ∃ Q, A ≤ Q ∧ C A.improvementMenu = Q.terms ∧
      ∀ B, A ≤ B → B ≠ Q → u B < u Q) :
    InfClosed {A : ContractAssignment seller W | (singleHospitalMarket seller C).Stable A.terms} :=
  singleHospitalMarket_infClosed_stable_of_supermodular seller h u hs hm

include hHiring hRSub hRIRC in
example [Finite X] (h : C.Consistent) (u : ContractAssignment seller (R (Set.range seller)) → P)
    (hs : ∀ A B, u A + u B ≤ u (A ⊔ B) + u (A ⊓ B))
    (hm : ∀ A, ∃ Q, A ≤ Q ∧ C A.improvementMenu = Q.terms ∧
      ∀ B, A ≤ B → B ≠ Q → u B < u Q) :
    ∃ D, C.IsCompletionOf seller D ∧ D.Substitutable ∧ D.Consistent ∧
      {A | (singleHospitalMarket seller D).Stable A} =
        {A | (singleHospitalMarket seller C).Stable A} :=
  singleHospital_exact_whole_stable_set_of_supermodular seller hHiring hRSub hRIRC h u hs hm

end Payoffs

-- The improvement interval is necessary even without finiteness or any IRC.
include hHiring in
example {D : ChoiceFunction X} (hComp : C.IsCompletionOf seller D) (hD : D.Substitutable)
    {A : ContractAssignment seller (R (Set.range seller))}
    (hA : (singleHospitalMarket seller D).Stable A.terms) :
    A.FixedOnImprovementInterval C :=
  singleHospitalMarket_fixedOnImprovementInterval_of_stable_completion hHiring hComp hD hA

-- No staffing axiom is needed on the entire improvement menu.
example {T : Set (ContractAssignment seller (R (Set.range seller)))}
    {A : ContractAssignment seller (R (Set.range seller))} (hA : A ∈ T) :
    cutoffCompletion seller R T A.improvementMenu = A.terms :=
  cutoffCompletion_eq_terms_on_improvementMenu hA

-- The target family may be finite even if the contract type is infinite.
example {W : Set S} {T : Set (ContractAssignment seller W)} (hf : T.Finite) :
    ContractAssignment.HasLeastAvailable T ↔ InfClosed T :=
  ContractAssignment.hasLeastAvailable_iff_infClosed_of_finite hf

-- The interval and cutoff criterion also covers infinite families.
include hHiring hRSub hRIRC in
example (T : Set (ContractAssignment seller (R (Set.range seller)))) :
    (∃ D, C.IsCompletionOf seller D ∧ D.Substitutable ∧ D.Consistent ∧
      {A | (singleHospitalMarket seller D).Stable A} = ContractAssignment.terms '' T) ↔
    (∀ A ∈ T, A.FixedOnImprovementInterval C) ∧
      (∀ A : ContractAssignment seller (R (Set.range seller)), IsTop A → A ∈ T) ∧
      ContractAssignment.HasLeastAvailable T :=
  singleHospital_attainable_stable_sets_iff_hasLeastAvailable hHiring hRSub hRIRC T

-- If no favourite exists, even the empty stable set is attainable.
include hHiring hRSub hRIRC in
example (h : ∀ A : ContractAssignment seller (R (Set.range seller)), ¬ IsTop A) :
    ∃ D, C.IsCompletionOf seller D ∧ D.Substitutable ∧ D.Consistent ∧
      {A | (singleHospitalMarket seller D).Stable A} = ∅ := by
  have he := (singleHospital_attainable_stable_sets_iff_hasLeastAvailable hHiring hRSub hRIRC ∅).mpr
    ⟨fun _ ha ↦ False.elim ha, fun A ht ↦ (h A ht).elim, by
      rintro Y ⟨A, ha, _⟩
      exact False.elim ha⟩
  simpa only [Set.image_empty] using he

-- No original hospital IRC or feasibility hypothesis is in scope.
include hHiring hRSub hRIRC in
example [Finite X] (T : Set (ContractAssignment seller (R (Set.range seller)))) :
    (∃ D, C.IsCompletionOf seller D ∧ D.Substitutable ∧ D.Consistent ∧
      {A | (singleHospitalMarket seller D).Stable A} = ContractAssignment.terms '' T) ↔
    (∀ A ∈ T, A.FixedOnImprovementInterval C) ∧
      ContractAssignment.favourite (R.choose_subset (Set.range seller)) ∈ T ∧ InfClosed T :=
  singleHospital_attainable_stable_sets_iff_fixedOnImprovementInterval hHiring hRSub hRIRC T

include hHiring hRSub hRIRC in
example [Finite X] :
    (∃ D, C.IsCompletionOf seller D ∧ D.Substitutable ∧ D.Consistent ∧
      {A | (singleHospitalMarket seller D).Stable A} =
        {A | (singleHospitalMarket seller C).Stable A}) ↔
    (∀ A : ContractAssignment seller (R (Set.range seller)),
      (singleHospitalMarket seller C).Stable A.terms → A.FixedOnImprovementInterval C) ∧
    InfClosed {A : ContractAssignment seller (R (Set.range seller)) |
      (singleHospitalMarket seller C).Stable A.terms} :=
  singleHospital_exact_whole_stable_set_iff_fixedOnImprovementInterval hHiring hRSub hRIRC

-- IRC on covering menus suffices to replace a preserving rule by an exact IRC witness.
include hHiring hRSub hRIRC hRestrictedIRC in
example :
    (∃ D, C.IsCompletionOf seller D ∧ D.Substitutable ∧
      ∀ A, (singleHospitalMarket seller C).Stable A → (singleHospitalMarket seller D).Stable A) ↔
    (∃ D, C.IsCompletionOf seller D ∧ D.Substitutable ∧ D.Consistent ∧
      {A | (singleHospitalMarket seller D).Stable A} =
        {A | (singleHospitalMarket seller C).Stable A}) :=
  singleHospital_preserves_whole_stable_set_iff_exact hHiring hRSub hRIRC hRestrictedIRC

-- No staffing substitutability, hospital IRC or regularity of D is assumed.
include hHiring hRIRC

example {D : ChoiceFunction X} (hComp : C.IsCompletionOf seller D) {Y : Set X}
    (hY : (singleHospitalMarket seller D).Stable Y) :
    ∃ A : ContractAssignment seller (R (Set.range seller)), A.terms = Y :=
  exists_contractAssignment_of_stable seller hHiring hRIRC hComp hY

example (Y : Set X) :
    (∀ D, C.IsCompletionOf seller D → (singleHospitalMarket seller D).Stable Y) ↔
      ∃ A : ContractAssignment seller (R (Set.range seller)), A.terms = Y ∧ IsTop A :=
  singleHospitalMarket_stable_under_all_completions_iff seller hHiring hRIRC

variable [Finite X]

example (Y : Set X) :
    (∀ D, C.IsCompletionOf seller D → (singleHospitalMarket seller D).Stable Y) ↔
      Y = (ContractAssignment.favourite (R.choose_subset (Set.range seller))).terms :=
  singleHospitalMarket_stable_under_all_completions_iff_eq_favourite seller hHiring hRIRC

example {D : ChoiceFunction X} (hComp : C.IsCompletionOf seller D) :
    (singleHospitalMarket seller D).Stable
      (ContractAssignment.favourite (R.choose_subset (Set.range seller))).terms :=
  singleHospitalMarket_favourite_stable seller hHiring hRIRC hComp

example : (singleHospitalMarket seller C).Stable
    (ContractAssignment.favourite (R.choose_subset (Set.range seller))).terms :=
  singleHospitalMarket_favourite_stable_original seller hHiring hRIRC

end Assignments

-- One doctor ranks smaller natural numbers higher. The family of all
-- assignments contains the favourite and is closed under binary meets.
-- The covering menu has no least assignment, since n + 1 is always worse than n.
example :
    ∃ T : Set (ContractAssignment (fun _ : ℕᵒᵈ ↦ ()) Set.univ),
      InfClosed T ∧ (∃ A ∈ T, IsTop A) ∧ ¬ ContractAssignment.HasLeastAvailable T := by
  let assign (n : ℕ) : ContractAssignment (fun _ : ℕᵒᵈ ↦ ()) Set.univ :=
    fun _ ↦ ⟨OrderDual.toDual n, Subsingleton.elim _ _⟩
  refine ⟨Set.univ, fun _ _ _ _ ↦ Set.mem_univ _, ⟨assign 0, Set.mem_univ _, ?_⟩, ?_⟩
  · intro B i
    exact Nat.zero_le (OrderDual.ofDual (B i).1)
  · intro h
    obtain ⟨K, _, _, least⟩ :=
      h.exists_least (Y := Set.univ) ⟨assign 0, Set.mem_univ _, Set.subset_univ _⟩
    let i : (Set.univ : Set Unit) := ⟨(), Set.mem_univ _⟩
    let n := OrderDual.ofDual (K i).1
    exact Nat.not_succ_le_self n (least (assign (n + 1)) (Set.mem_univ _) (Set.subset_univ _) i)

include hHiring in
example : C.SubstitutablyCompletable seller ↔
    R.SubstitutableOn (fun I ↦ I ⊆ Set.range seller) :=
  substitutablyCompletable_iff_hiring_substitutableOn_range hHiring

include hHiring in
example : (uniformCompletion seller R C).Substitutable ↔
    C.SubstitutablyCompletable seller ∧ C.SubstitutableOn (Covers seller (R (Set.range seller))) :=
  uniformCompletion_substitutable_iff hHiring

-- To exclude a double hire we need only the upper bound on who is hired.
example (hW : ∀ Y, Covers seller (R (Set.range seller)) Y → seller '' C Y ⊆ R (Set.range seller))
    (hp : FeasibleOnPairMenus seller R C) (h :
      C.SubstitutableOn (Covers seller (R (Set.range seller)))) :
    ∀ Y, Covers seller (R (Set.range seller)) Y → Set.InjOn seller (C Y) :=
  feasible_of_substitutableOn_covers h hW hp

-- Neither implication assumes anything about hiring on partial menus.
example (hW : ∀ Y, Covers seller (R (Set.range seller)) Y → seller '' C Y = R (Set.range seller)) :
    C.SubstitutableOn (Covers seller (R (Set.range seller))) ∧ FeasibleOnPairMenus seller R C ↔
      C.ConsistentOn (Covers seller (R (Set.range seller))) ∧ OwnOffersDetermineTerm seller R C :=
  contraction_and_pairMenus_iff_consistentOn_covers_and_ownTerms hW

include hHiring hCIRC in
example (hp : FeasibleOnPairMenus seller R C) :
    C.SubstitutableOn (Covers seller (R (Set.range seller))) ↔ OwnOffersDetermineTerm seller R C :=
  substitutableOn_covers_iff_ownOffersDetermineTerm hHiring hp hCIRC

include hHiring hRSub in
example : C.SubstitutableOn (Covers seller (R (Set.range seller))) ↔
    ∃ D : ChoiceFunction X, C.IsCompletionOf seller D ∧ D.Substitutable ∧
      ∀ Y, Covers seller (R (Set.range seller)) Y → D Y = C Y :=
  substitutableOn_covers_iff_exists_agreeing_completion hHiring hRSub

-- The completion can be chosen after observing the profile. Only inclusion is required.
example : HasProfilewisePreservingCompletion seller C ↔
    ∀ p : ∀ i, LinearOrder {x : X // seller x = i}, letI := p
      ∃ D : ChoiceFunction X, C.IsCompletionOf seller D ∧ D.Substitutable ∧
        ∀ Y : Set X, (singleHospitalMarket seller C).Stable Y →
          (singleHospitalMarket seller D).Stable Y :=
  Iff.rfl

-- Even on an infinite contract type, a substitutable completion adds no stable outcome.
example {D : ChoiceFunction X} [∀ i, LinearOrder {x : X // seller x = i}]
    (hComp : C.IsCompletionOf seller D) (hD : D.Substitutable)
    {A : Set X} (hA : (singleHospitalMarket seller D).Stable A) :
      (singleHospitalMarket seller C).Stable A :=
  singleHospitalMarket_stable_of_substitutable_completion hComp hD hA

example {D : ChoiceFunction X} : PreservesStabilityForAllProfiles seller C D ↔
    ∀ p : ∀ i, LinearOrder {x : X // seller x = i}, letI := p
      ∀ A : Set X, (singleHospitalMarket seller C).Stable A →
        (singleHospitalMarket seller D).Stable A :=
  Iff.rfl

example {D : ChoiceFunction X} [∀ i, LinearOrder {x : X // seller x = i}]
    (hComp : C.IsCompletionOf seller D) (hD : D.Substitutable)
    (h : PreservesStabilityForAllProfiles seller C D) (A : Set X) :
    (singleHospitalMarket seller C).Stable A ↔ (singleHospitalMarket seller D).Stable A :=
  h.stable_iff hComp hD

-- Agreement and the upper bound can be compared before introducing rankings.
include hHiring hFeas in
example {D : ChoiceFunction X} (hComp : C.IsCompletionOf seller D) (hD : D.Substitutable) :
    D ≤ uniformCompletion seller R C ↔
      ∀ Y, Covers seller (R (Set.range seller)) Y → D Y = C Y :=
  le_uniformCompletion_iff_agree_on_covers hHiring hFeas hComp hD

-- All preservation statements work with arbitrary contract types.
include hCIRC in
example [∀ i, LinearOrder {x : X // seller x = i}]
    (hf : Set.InjOn seller (C Set.univ)) :
    (singleHospitalMarket seller C).Stable (C Set.univ) :=
  singleHospitalMarket_stable_choice_univ hf hCIRC

-- The strong converse uses exact hiring on covering menus only.
include hFeas hRestrictedIRC in
example (hW : ∀ Y, Covers seller (R (Set.range seller)) Y → seller '' C Y = R (Set.range seller))
    (h : HasProfilewisePreservingCompletion seller C) :
      C.SubstitutableOn (Covers seller (R (Set.range seller))) :=
  substitutableOn_covers_of_profilewise_preservation hW hFeas hRestrictedIRC h

include hHiring hFeas hRestrictedIRC in
example : HasProfilewisePreservingCompletion seller C ↔
    C.SubstitutablyCompletable seller ∧ C.SubstitutableOn (Covers seller (R (Set.range seller))) :=
  profilewise_preservation_iff_completable_and_contraction
    hHiring hFeas hRestrictedIRC

include hHiring hFeas hRestrictedIRC in
example : HasProfilewisePreservingCompletion seller C ↔
    (uniformCompletion seller R C).Substitutable :=
  profilewise_preservation_iff_uniformCompletion_substitutable hHiring hFeas hRestrictedIRC

include hHiring hFeas hRSub hRestrictedIRC in
example : C.SubstitutableOn (Covers seller (R (Set.range seller))) ↔
    HasProfilewisePreservingCompletion seller C :=
  substitutableOn_covers_iff_profilewise_preservation hHiring hFeas hRSub hRestrictedIRC

-- Only represented doctors matter for staffing IRC and substitutability.
include hHiring in
example (hp : FeasibleOnPairMenus seller R C) (hComp : C.SubstitutablyCompletable seller)
    (hR : R.ConsistentOn (fun I ↦ I ⊆ Set.range seller)) (h :
      C.SubstitutableOn (Covers seller (R (Set.range seller)))) :
    ∃ D : ChoiceFunction X, C.IsCompletionOf seller D ∧ D.Substitutable ∧ D.Consistent ∧
      ∀ p : ∀ i, LinearOrder {x : X // seller x = i}, letI := p
        ∀ Y : Set X, (singleHospitalMarket seller C).Stable Y ↔
          (singleHospitalMarket seller D).Stable Y :=
  exists_uniform_completion_of_substitutableOn_covers hHiring hp hComp hR h

include hHiring hFeas hCIRC in
example : HasProfilewisePreservingCompletion seller C ↔
    ∃ D : ChoiceFunction X, C.IsCompletionOf seller D ∧ D.Substitutable ∧ D.Consistent ∧
      ∀ p : ∀ i, LinearOrder {x : X // seller x = i}, letI := p
        ∀ Y : Set X, (singleHospitalMarket seller C).Stable Y ↔
          (singleHospitalMarket seller D).Stable Y :=
  profilewise_preservation_iff_uniform_preservation hHiring hFeas hCIRC

include hHiring hRIRC in
example [∀ i, LinearOrder {x : X // seller x = i}] (Y : Set X) :
    (singleHospitalMarket seller (uniformCompletion seller R C)).Stable Y ↔
      (singleHospitalMarket seller C).Stable Y :=
  singleHospitalMarket_stable_uniformCompletion_iff hHiring hRIRC

include hHiring hFeas hRestrictedIRC in
example :
    IsGreatest {D | C.IsCompletionOf seller D ∧ D.Substitutable ∧
      PreservesStabilityForAllProfiles seller C D} (uniformCompletion seller R C) ↔
        HasProfilewisePreservingCompletion seller C :=
  isGreatest_uniformCompletion_iff_profilewise_preservation hHiring hFeas hRestrictedIRC

-- The three comparison classes impose different restrictions on competitors.
example : IsGreatest {D | C.IsCompletionOf seller D}
    (ChoiceFunction.unrestrictedCompletion seller C) :=
  ChoiceFunction.isGreatest_unrestrictedCompletion seller C

include hHiring in
example (h : C.SubstitutablyCompletable seller) :
    ChoiceFunction.substituteEnvelope seller C = allTermsOfChosenDoctors seller R :=
  substituteEnvelope_eq_allTermsOfChosenDoctors hHiring h

include hHiring in
example : (uniformCompletion seller R C).Consistent ↔
    R.ConsistentOn (fun I ↦ I ⊆ Set.range seller) ∧
      C.ConsistentOn (Covers seller (R (Set.range seller))) :=
  uniformCompletion_consistent_iff hHiring

-- The gap between ordinary and IRC preservation is staffing IRC on the range.
include hHiring hFeas hRestrictedIRC in
example :
    (∃ D, C.IsCompletionOf seller D ∧ D.Substitutable ∧ D.Consistent ∧
      ∀ p : ∀ i, LinearOrder {x : X // seller x = i}, letI := p
        ∀ Y : Set X, (singleHospitalMarket seller C).Stable Y ↔
          (singleHospitalMarket seller D).Stable Y) ↔
      HasProfilewisePreservingCompletion seller C ∧ R.ConsistentOn (fun I ↦ I ⊆ Set.range seller) :=
  uniform_preservation_with_irc_iff hHiring hFeas hRestrictedIRC

include hHiring hFeas hRestrictedIRC in
example : HasProfilewisePreservingCompletion seller C ↔
    ∃ D, C.IsCompletionOf seller D ∧ D.Substitutable ∧
      PreservesStabilityForAllProfiles seller C D :=
  profilewise_preservation_iff_uniform_of_consistentOn_covers hHiring hFeas hRestrictedIRC

-- Covering-menu agreement does not require a staffing identity on partial menus.
example (hW : ∀ Y, Covers seller (R (Set.range seller)) Y → seller '' C Y = R (Set.range seller))
    (hf : FeasibleOnPairMenus seller R C) {D : ChoiceFunction X}
    (hComp : C.IsCompletionOf seller D) (hD : D.Substitutable) :
    PreservesStabilityForAllProfiles seller C D ↔
      ∀ Y, Covers seller (R (Set.range seller)) Y → D Y = C Y :=
  preservesStabilityForAllProfiles_iff_agree_of_pairMenus hW hf hComp hD

-- No general covering-menu feasibility assumption occurs in these fixed-rule tests.
include hHiring in
example (hW : ∀ Y, Covers seller (R (Set.range seller)) Y → seller '' C Y = R (Set.range seller))
    (hf : FeasibleOnPairMenus seller R C) {D : ChoiceFunction X}
    (hComp : C.IsCompletionOf seller D) (hD : D.Substitutable) :
    PreservesStabilityForAllProfiles seller C D ↔ D ≤ uniformCompletion seller R C :=
  preservesStabilityForAllProfiles_iff_le_of_pairMenus hHiring hW hf hComp hD

include hHiring in
example (hW : ∀ Y, Covers seller (R (Set.range seller)) Y → seller '' C Y = R (Set.range seller))
    (hf : FeasibleOnPairMenus seller R C) :
    (∃ D, C.IsCompletionOf seller D ∧ D.Substitutable ∧
      PreservesStabilityForAllProfiles seller C D) ↔
      (uniformCompletion seller R C).Substitutable :=
  uniform_preservation_iff_uniformCompletion_substitutable hHiring hW hf

-- No exact staffing assumption is needed to identify the extra cost of IRC.
include hHiring in
example (hf : FeasibleOnPairMenus seller R C) :
    (∃ D, C.IsCompletionOf seller D ∧ D.Substitutable ∧ D.Consistent ∧
      PreservesStabilityForAllProfiles seller C D) ↔
    (∃ D, C.IsCompletionOf seller D ∧ D.Substitutable ∧
      PreservesStabilityForAllProfiles seller C D) ∧
      R.ConsistentOn (fun I ↦ I ⊆ Set.range seller) :=
  uniform_preservation_with_irc_iff_of_pairMenus hHiring hf

-- Neither hospital rule needs IRC for the fixed-rule tests.
include hHiring hFeas hRIRC in
example {D : ChoiceFunction X} (hComp : C.IsCompletionOf seller D) (hD : D.Substitutable) :
    PreservesStabilityForAllProfiles seller C D ↔
      ∀ Y, Covers seller (R (Set.range seller)) Y → D Y = C Y :=
  preservesStabilityForAllProfiles_iff_agree_on_covers hHiring hFeas hRIRC hComp hD

include hHiring hFeas hRIRC in
example {D : ChoiceFunction X} (hComp : C.IsCompletionOf seller D) (hD : D.Substitutable) :
    PreservesStabilityForAllProfiles seller C D ↔ D ≤ uniformCompletion seller R C :=
  preservesStabilityForAllProfiles_iff_le_uniformCompletion hHiring hFeas hRIRC hComp hD

-- Membership and the pointwise upper bound hold for the same constructed completion.
include hHiring hRIRC hRSub in
example (hp : FeasibleOnPairMenus seller R C) (h :
    C.SubstitutableOn (Covers seller (R (Set.range seller)))) :
    IsGreatest {D | C.IsCompletionOf seller D ∧ D.Substitutable ∧
      PreservesStabilityForAllProfiles seller C D} (uniformCompletion seller R C) :=
  isGreatest_uniformCompletion hHiring hp hRSub hRIRC h
