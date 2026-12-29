/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

import MathEconLib

/-!
# Public API for preservation across doctor profiles

The market transfer result needs no IRC assumptions. The roster tests distinguish
the two quantifier orders and test the pointwise bound without imposing IRC on
the competing completion.
-/

open MathEconLib.Choice MathEconLib.Matching

-- Transfer uses neither finiteness nor IRC, even with several buyers.
example {B S X : Type*} (M : Market B S X) (D : B → ChoiceFunction X)
    (hComp : ∀ b, (M.choiceB b).IsCompletionOf M.seller (D b))
    (hSub : ∀ b, (D b).Substitutable) (hUnit : M.SellersUnitDemand)
    (hS : ∀ s, (M.choiceS s).Substitutable) {A : Set X}
    (hA : (M.withBuyerCompletions D hComp hSub).Stable A) : M.Stable A :=
  M.stable_of_withBuyerCompletions D hComp hSub hUnit hS hA

variable {X S : Type*} {seller : X → S} {R : ChoiceFunction S} {C : ChoiceFunction X}
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hFeas : ∀ Y, RepresentsFinalRoster seller R Y → Set.InjOn seller (C Y))
    (hRSub : R.Substitutable) (hRIRC : R.Consistent) (hCIRC : C.Consistent)

include hRoster in
example : C.SubstitutablyCompletable seller ↔
    ∀ ⦃I J : Set S⦄, I ⊆ J → J ⊆ Set.range seller → R J ∩ I ⊆ R I :=
  substitutablyCompletable_iff_roster_contraction hRoster

include hRoster in
example : (uniformRosterCompletion seller R C).Substitutable ↔
    C.SubstitutablyCompletable seller ∧ FullRosterContraction seller R C :=
  uniformRosterCompletion_substitutable_iff hRoster

include hRoster hFeas hCIRC in
example : FullRosterContraction seller R C ↔ OwnTermsDetermineChoice seller R C :=
  fullRosterContraction_iff_ownTermsDetermineChoice hRoster hFeas hCIRC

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

include hRoster hFeas hCIRC in
example (h : HasProfilewiseRosterPreservation seller C) : FullRosterContraction seller R C :=
  fullRosterContraction_of_profilewise_preservation hRoster hFeas hCIRC h

include hRoster hFeas hCIRC in
example : HasProfilewiseRosterPreservation seller C ↔
    C.SubstitutablyCompletable seller ∧ FullRosterContraction seller R C :=
  profilewise_preservation_iff_completable_and_contraction
    hRoster hFeas hCIRC

include hRoster hFeas hRSub hCIRC in
example : FullRosterContraction seller R C ↔ HasProfilewiseRosterPreservation seller C :=
  fullRosterContraction_iff_profilewise_preservation hRoster hFeas hRSub hCIRC

-- One completion gives exact equality at every profile without original hospital IRC.
include hRoster hFeas hRSub hRIRC in
example (h : FullRosterContraction seller R C) :
    ∃ D : ChoiceFunction X, C.IsCompletionOf seller D ∧ D.Substitutable ∧ D.Consistent ∧
      ∀ p : ∀ i, LinearOrder {x : X // seller x = i}, letI := p
        ∀ Y : Set X, (rosterMarket seller C).Stable Y ↔ (rosterMarket seller D).Stable Y :=
  exists_uniform_completion_of_fullRosterContraction hRoster hFeas hRSub hRIRC h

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

include hRoster hFeas hCIRC in
example :
    IsGreatest {D | C.IsCompletionOf seller D ∧ D.Substitutable ∧
      PreservesRosterStability seller C D} (uniformRosterCompletion seller R C) ↔
        HasProfilewiseRosterPreservation seller C :=
  isGreatest_uniformRosterCompletion_iff_profilewise_preservation hRoster hFeas hCIRC

-- Neither hospital rule needs IRC for the fixed-rule tests.
include hRoster hFeas hRIRC
example {D : ChoiceFunction X} (hComp : C.IsCompletionOf seller D) (hD : D.Substitutable) :
    PreservesRosterStability seller C D ↔
      ∀ Y, RepresentsFinalRoster seller R Y → D Y = C Y :=
  preservesRosterStability_iff_agree_on_full hRoster hFeas hRIRC hComp hD

example {D : ChoiceFunction X} (hComp : C.IsCompletionOf seller D) (hD : D.Substitutable) :
    PreservesRosterStability seller C D ↔ D ≤ uniformRosterCompletion seller R C :=
  preservesRosterStability_iff_le_uniformRosterCompletion hRoster hFeas hRIRC hComp hD

-- Membership and the pointwise upper bound hold for the same constructed completion.
include hRSub in
example (h : FullRosterContraction seller R C) :
    IsGreatest {D | C.IsCompletionOf seller D ∧ D.Substitutable ∧
      PreservesRosterStability seller C D} (uniformRosterCompletion seller R C) :=
  isGreatest_uniformRosterCompletion hRoster hFeas hRSub hRIRC h
