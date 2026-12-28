/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

import MathEconLib

/-!
# Public API for preservation across doctor profiles

The extension result needs no doctor orders. The two preservation statements below
deliberately put the completion on opposite sides of the quantifier over rankings.
-/

open MathEconLib.Choice MathEconLib.Matching

variable {X S : Type*} {seller : X → S} {R : ChoiceFunction S} {C : ChoiceFunction X}
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hFeas : ∀ Y, Set.InjOn seller (C Y))
    (hRSub : R.Substitutable) (hRIRC : R.Consistent) (hCIRC : C.Consistent)

include hRoster hFeas hRIRC hCIRC in
example : FullRosterContraction seller R C ↔ OwnTermsDetermineChoice seller R C :=
  fullRosterContraction_iff_ownTermsDetermineChoice hRoster hFeas hRIRC hCIRC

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

variable [Finite X]

-- In particular, the converse uses no substitutability assumption on R.
include hRoster hFeas hRIRC hCIRC in
example (h : HasProfilewiseRosterPreservation seller C) : FullRosterContraction seller R C :=
  fullRosterContraction_of_profilewise_preservation hRoster hFeas hRIRC hCIRC h

include hRoster hFeas hRSub hRIRC hCIRC

example : FullRosterContraction seller R C ↔ HasProfilewiseRosterPreservation seller C :=
  fullRosterContraction_iff_profilewise_preservation hRoster hFeas hRSub hRIRC hCIRC

-- One completion gives exact equality at every profile.
example (h : FullRosterContraction seller R C) :
    ∃ D : ChoiceFunction X, C.IsCompletionOf seller D ∧ D.Substitutable ∧ D.Consistent ∧
      ∀ p : ∀ i, LinearOrder {x : X // seller x = i}, letI := p
        ∀ Y : Set X, (rosterMarket seller C).Stable Y ↔ (rosterMarket seller D).Stable Y :=
  exists_uniform_completion_of_fullRosterContraction hRoster hFeas hRSub hRIRC hCIRC h

example : HasProfilewiseRosterPreservation seller C ↔
    ∃ D : ChoiceFunction X, C.IsCompletionOf seller D ∧ D.Substitutable ∧ D.Consistent ∧
      ∀ p : ∀ i, LinearOrder {x : X // seller x = i}, letI := p
        ∀ Y : Set X, (rosterMarket seller C).Stable Y ↔ (rosterMarket seller D).Stable Y :=
  profilewise_preservation_iff_uniform_preservation hRoster hFeas hRSub hRIRC hCIRC

example [∀ i, LinearOrder {x : X // seller x = i}]
    (h : FullRosterContraction seller R C) (Y : Set X) :
    (rosterMarket seller (uniformRosterCompletion seller R C)).Stable Y ↔
      (rosterMarket seller C).Stable Y :=
  rosterMarket_stable_uniformRosterCompletion_iff hRoster hFeas hRSub hRIRC hCIRC h
