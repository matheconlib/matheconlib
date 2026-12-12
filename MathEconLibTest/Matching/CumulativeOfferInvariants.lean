/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

import MathEconLib.Matching
import MathEconLibTest.Matching.CumulativeOffer

/-!
# Cumulative offer invariant clients

The positive example has two tied acceptable contracts for one proposer. The buyer
chooses every available contract, so its off-run choices are not counterparty feasible.
Nevertheless valid runs and finite policies have feasible, acceptable held contracts.
The earlier recall example witnesses the need for substitutability.
-/

-- The model and its supporting lemmas are local test fixtures.
set_option linter.privateModule false

open MathEconLib.Choice MathEconLib.Preferences
open MathEconLib.Matching MathEconLib.Matching.CumulativeOffer
open CumulativeOfferProcess

namespace MathEconLibTest.Matching.CumulativeOfferInvariants

private def allChoice : ChoiceFunction (Fin 2) where
  toFun A := A
  choose_subset := fun _ ↦ Set.Subset.rfl

private def tied : CumulativeOfferProcess Unit Unit (Fin 2) where
  buyer _ := ()
  seller _ := ()
  choiceB _ := allChoice
  pref _ := CompletePreference.ofUtility (fun o ↦ if o.isSome then (1 : ℕ) else 0)

private theorem substitutable : ∀ b, (tied.choiceB b).Substitutable := by
  intro b x A D _ hx
  exact (hx (Set.mem_insert x A)).elim

private theorem consistent : ∀ b, (tied.choiceB b).Consistent := by
  intro b A D hAD hDA
  exact Set.Subset.antisymm hDA hAD

/-- Both distinct contracts are selected off the run, despite having the same proposer. -/
example : ¬ Set.InjOn tied.seller (tied.choiceB () Set.univ) := by
  intro h
  have he : (0 : Fin 2) = 1 := h (Set.mem_univ 0) (Set.mem_univ 1) rfl
  exact (by decide : (0 : Fin 2) ≠ 1) he

private theorem first_admissible : tied.Admissible ∅ 0 := by
  refine ⟨(), ⟨0, rfl⟩, rfl, ?_, ?_⟩
  · intro x hx
    exact (tied.heldContracts_subset ∅ hx).elim
  · refine ⟨⟨by simp, ?_⟩, ?_⟩
    · change (0 : ℕ) ≤ 1 ∧ ¬ (1 : ℕ) ≤ 0
      omega
    · intro y _
      change (1 : ℕ) ≤ 1
      exact le_rfl

private theorem first_run : tied.Run [{0}] :=
  Run.cons Run.nil ((tied.validBatch_singleton_iff ∅ 0).2 first_admissible)

/-- The invariant applies even though the buyer fails off-run counterparty feasibility. -/
example : Set.InjOn tied.seller (tied.heldContracts (offers [{0}])) :=
  first_run.heldContracts_injOn tied substitutable

/-- Weak ties do not weaken strict acceptability relative to nonparticipation. -/
example : ∀ x ∈ tied.heldContracts (offers [{0}]), tied.StrictlyAcceptable x :=
  first_run.strictlyAcceptable_heldContracts tied

/-- A contract tied with the outside option is excluded from strict acceptability. -/
example (x : Fin 2) : ¬ ({ tied with
    pref := fun _ ↦ CompletePreference.ofUtility (fun _ ↦ (0 : ℕ)) }).StrictlyAcceptable x :=
  fun h ↦ h.2 le_rfl

/-- Any valid history-dependent batch policy inherits seller feasibility. -/
example {π : Policy (Fin 2)} (hp : tied.ValidPolicy π) :
    Set.InjOn tied.seller (tied.rawOutcome π) :=
  tied.rawOutcome_injOn substitutable hp

/-- Buyer IRC is used independently of the feasibility argument. -/
example (A : Set (Fin 2)) :
    tied.choiceB () {x ∈ tied.heldContracts A | tied.buyer x = ()} =
      {x ∈ tied.heldContracts A | tied.buyer x = ()} :=
  tied.choice_heldContracts_eq_of_consistent consistent A ()

/-- A market whose own-menu choices accept every available contract on both sides.
The cumulative offer process still offers at most one contract for its only proposer. -/
private def tiedMarket : Market Unit Unit (Fin 2) where
  buyer := tied.buyer
  seller := tied.seller
  choiceB := tied.choiceB
  choiceS _ := allChoice
  buyer_eq_of_mem := by intro b Y x _; cases b; rfl
  seller_eq_of_mem := by intro s Y x _; cases s; rfl

private theorem seller_local (s : Unit) (A : Set (Fin 2)) :
    tiedMarket.choiceS s (tiedMarket.sellerSide s A) = tiedMarket.choiceS s A := by
  cases s
  ext x
  simp [tiedMarket, Market.sellerSide, tied, allChoice]

private theorem accepts_singleton (x : Fin 2) :
    x ∈ tiedMarket.choiceS (tiedMarket.seller x) {x} := Set.mem_singleton x

/-- The first held contract is individually rational in the tied market. -/
example : tiedMarket.IndRational (tied.heldContracts (offers [{0}])) :=
  indRational_of_run tiedMarket tied.pref substitutable consistent seller_local
    (fun x _ ↦ accepts_singleton x) first_run

/-- Execute the fixed-order policy in the same market and apply the finite-policy IR theorem. -/
example : tiedMarket.IndRational
    (tied.rawOutcome (liftStatePolicy (tied.fixedOrder inferInstance))) :=
  indRational_rawOutcome tiedMarket tied.pref substitutable consistent seller_local
    (fun x _ ↦ accepts_singleton x) ((tied.fixedOrder_valid_of_finite inferInstance).lift tied)

private abbrev strictOrder (s : Unit) : LinearOrder (Option (tied.Own s)) :=
  inferInstanceAs (LinearOrder (WithBot (tied.Own s)))

private def strictMarket : Market Unit Unit (Fin 2) :=
  Market.ofSellerPreferences tied.buyer tied.seller tied.choiceB tiedMarket.buyer_eq_of_mem
    strictOrder

private def strictProcess : CumulativeOfferProcess Unit Unit (Fin 2) :=
  ofMarket strictMarket (fun s ↦ CompletePreference.ofLinearOrder (strictOrder s))

/-- Contract 1 ranks above every other offer and the outside option. -/
private theorem strict_run : strictProcess.Run [{1}] := by
  apply Run.cons Run.nil
  apply (strictProcess.validBatch_singleton_iff ∅ 1).2
  refine ⟨(), ⟨1, rfl⟩, rfl, ?_, ⟨⟨by simp, ?_⟩, ?_⟩⟩
  · intro x hx
    exact (strictProcess.heldContracts_subset ∅ hx).elim
  · change (⊥ : WithBot (tied.Own ())) ≤ ↑(⟨1, rfl⟩ : tied.Own ()) ∧
      ¬ (↑(⟨1, rfl⟩ : tied.Own ()) : WithBot (tied.Own ())) ≤ ⊥
    exact ⟨bot_le, WithBot.not_coe_le_bot _⟩
  · intro y _
    change (↑y : WithBot (tied.Own ())) ≤ ↑(⟨1, rfl⟩ : tied.Own ())
    exact WithBot.coe_le_coe.mpr (Fin.le_last y.val)

/-- Apply the preference-constructor specialization to an actual nonempty run. -/
example : strictMarket.IndRational (strictProcess.heldContracts (offers [{1}])) :=
  indRational_ofSellerPreferences_of_run tied.buyer tied.seller tied.choiceB
    tiedMarket.buyer_eq_of_mem strictOrder substitutable consistent strict_run

/-- The recalled-contract example cannot satisfy buyer substitutability. -/
example : ¬ ∀ b, (CumulativeOffer.market.choiceB b).Substitutable := by
  intro hsub
  have hf := CumulativeOffer.sequential_run.heldContracts_injOn CumulativeOffer.market hsub
  rw [CumulativeOffer.sequential_heldContracts] at hf
  have he : (0 : Fin 3) = 2 := hf (by simp) (by simp) rfl
  exact (by decide : (0 : Fin 3) ≠ 2) he

end MathEconLibTest.Matching.CumulativeOfferInvariants
