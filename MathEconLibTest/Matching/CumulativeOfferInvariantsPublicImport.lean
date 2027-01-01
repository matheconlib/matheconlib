/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

import MathEconLib.Matching

/-! # Public signatures for cumulative-offer feasibility and individual rationality -/

open MathEconLib.Choice MathEconLib.Preferences
open MathEconLib.Matching MathEconLib.Matching.CumulativeOffer
open CumulativeOfferProcess

variable {B S X : Type*} (P : CumulativeOfferProcess B S X)

example (hsub : ∀ b, (P.choiceB b).Substitutable) :
    Monotone (fun A ↦ A \ P.heldContracts A) := P.rejected_mono hsub

example (A : Set X) (b : B) (hidem : ∀ Y, P.choiceB b (P.choiceB b Y) = P.choiceB b Y) :
    P.choiceB b {x ∈ P.heldContracts A | P.buyer x = b} =
      {x ∈ P.heldContracts A | P.buyer x = b} :=
  P.choice_heldContracts_eq A b hidem

example {h : List (Set X)} (hr : P.Run h) :
    ∀ x ∈ P.heldContracts (offers h), P.StrictlyAcceptable x :=
  hr.strictlyAcceptable_heldContracts P

example [Finite X] {π : Policy X} (hp : P.ValidPolicy π) :
    ∀ x ∈ P.rawOutcome π, P.StrictlyAcceptable x :=
  (P.execute_run hp _).strictlyAcceptable_heldContracts P

variable (M : Market B S X) (pref : ∀ s, CompletePreference (Option {x : X // M.seller x = s}))
    (hsub : ∀ b, (M.choiceB b).Substitutable)
    (haccept : ∀ x, (ofMarket M pref).StrictlyAcceptable x → x ∈ M.choiceS (M.seller x) {x})

example {h : List (Set X)} (hr : (ofMarket M pref).Run h) :
    M.ManyToOneFeasible ((ofMarket M pref).heldContracts (offers h)) :=
  manyToOneFeasible_of_run M pref hsub hr

example (hlocal : M.Local) {h : List (Set X)} (hr : (ofMarket M pref).Run h) :
    M.IndRational ((ofMarket M pref).heldContracts (offers h)) :=
  indRational_of_run_of_local M pref hsub hlocal haccept hr

example (hcons : ∀ b, (M.choiceB b).Consistent)
    (hlocal : ∀ s A, M.choiceS s (M.sellerSide s A) = M.choiceS s A)
    {h : List (Set X)} (hr : (ofMarket M pref).Run h) :
    M.IndRational ((ofMarket M pref).heldContracts (offers h)) :=
  indRational_of_run M pref hsub hcons hlocal haccept hr

example [Finite X] (hlocal : M.Local) {π : Policy X} (hp : (ofMarket M pref).ValidPolicy π) :
    M.IndRational ((ofMarket M pref).rawOutcome π) :=
  indRational_rawOutcome_of_local M pref hsub hlocal haccept hp

example (buyer : X → B) (seller : X → S) (choiceB : B → ChoiceFunction X)
    (hB : ∀ ⦃b Y x⦄, x ∈ choiceB b Y → buyer x = b)
    (order : ∀ s, LinearOrder (Option {x : X // seller x = s}))
    (hsub : ∀ b, (choiceB b).Substitutable)
    (hlocal : ∀ b A, choiceB b {x ∈ A | buyer x = b} = choiceB b A)
    {h : List (Set X)} :
    let market := Market.ofSellerPreferences buyer seller choiceB hB order
    let process := ofMarket market (fun s ↦ CompletePreference.ofLinearOrder (order s))
    process.Run h → market.IndRational (process.heldContracts (offers h)) :=
  indRational_ofSellerPreferences_of_run_of_local buyer seller choiceB hB order hsub hlocal
