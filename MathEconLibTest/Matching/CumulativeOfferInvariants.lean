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

In the first market, one seller is indifferent between two contracts and prefers both to
being unmatched. The buyer would take both together, but only one is offered along any
nonempty valid run. We also check the fixed-order policy and a strict seller ranking.

Two examples distinguish the hypotheses. In the recall example from
`MathEconLibTest.Matching.CumulativeOffer`, feasibility fails without substitutability.
In the two-buyer example below, substitutable buyers each accept their contract in isolation
and reject it in the presence of the other buyer's contract. Feasibility holds, but individual
rationality fails without buyer locality.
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

/-- If offered both contracts together, the buyer would take both from the same seller. -/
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

/-- The held set is feasible even though the buyer would take both contracts together. -/
example : Set.InjOn tied.seller (tied.heldContracts (offers [{0}])) :=
  first_run.heldContracts_injOn tied substitutable

/-- Indifference between contracts is compatible with strict preference over being unmatched. -/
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

/-- Under IRC the buyer accepts its held contracts when offered just those contracts. -/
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

/-- Both agents choose their assigned contracts from the first round's held set. -/
example : tiedMarket.IndRational (tied.heldContracts (offers [{0}])) :=
  indRational_of_run tiedMarket tied.pref substitutable consistent seller_local
    (fun x _ ↦ accepts_singleton x) first_run

/-- The fixed-order policy yields an individually rational allocation in the tied market. -/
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

/-- Offering contract 1 under the strict ranking yields an individually rational allocation. -/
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

/-! ## Buyer locality

Contract `i` joins seller `i` to buyer `i`. Each seller strictly prefers their sole contract
to being unmatched. A buyer takes its contract only if every contract on the menu is its own.
Shrinking a menu preserves this condition, but adding the other buyer's contract destroys it.
-/

private def isolatedChoice (b : Fin 2) : ChoiceFunction (Fin 2) where
  toFun A := {x ∈ A | ∀ y ∈ A, y = b}
  choose_subset := fun _ _ hx ↦ hx.1

private abbrev pairOrder (s : Fin 2) : LinearOrder (Option {x : Fin 2 // x = s}) :=
  inferInstanceAs (LinearOrder (WithBot {x : Fin 2 // x = s}))

private def pairs : Market (Fin 2) (Fin 2) (Fin 2) :=
  Market.ofSellerPreferences id id isolatedChoice (by
    intro b A x hx
    exact hx.2 x hx.1) pairOrder

private def pairProcess : CumulativeOfferProcess (Fin 2) (Fin 2) (Fin 2) :=
  ofMarket pairs (fun s ↦ CompletePreference.ofLinearOrder (pairOrder s))

private theorem pairs_substitutable : ∀ b, (pairs.choiceB b).Substitutable := by
  intro b
  apply ChoiceFunction.substitutable_iff_chernoff.mpr
  intro A D hAD x hx
  exact ⟨hx.2, fun y hy ↦ hx.1.2 y (hAD hy)⟩

private theorem pairs_run : pairProcess.Run [Set.univ] := by
  apply Run.cons Run.nil
  refine ⟨Set.univ_nonempty, ?_, fun _ _ _ _ h ↦ h⟩
  intro x _
  refine ⟨x, ⟨x, rfl⟩, rfl, ?_, ⟨⟨by simp, ?_⟩, ?_⟩⟩
  · intro y hy
    exact (pairProcess.heldContracts_subset ∅ hy).elim
  · change (⊥ : WithBot (pairProcess.Own x)) ≤ ↑(⟨x, rfl⟩ : pairProcess.Own x) ∧
      ¬ (↑(⟨x, rfl⟩ : pairProcess.Own x) : WithBot (pairProcess.Own x)) ≤ ⊥
    exact ⟨bot_le, WithBot.not_coe_le_bot _⟩
  · intro y _
    change (↑y : WithBot (pairProcess.Own x)) ≤ ↑(⟨x, rfl⟩ : pairProcess.Own x)
    exact WithBot.coe_le_coe.mpr (le_of_eq (Subtype.ext y.property))

private theorem pairs_held (x : Fin 2) : x ∈ pairProcess.heldContracts (offers [Set.univ]) :=
  ⟨x, ⟨Or.inr (Set.mem_univ x), rfl⟩, fun _ hy ↦ hy.2⟩

/-- Own menus yield both contracts. In the joint allocation, buyer 0 rejects contract 0
because contract 1 is present. Thus support and substitutability alone do not give buyer IR. -/
example :
    pairs.ManyToOneFeasible (pairProcess.heldContracts (offers [Set.univ])) ∧
      ¬ pairs.IndRational (pairProcess.heldContracts (offers [Set.univ])) := by
  refine ⟨manyToOneFeasible_of_run pairs pairProcess.pref pairs_substitutable pairs_run, ?_⟩
  intro hir
  have h := pairs.mem_choiceB_of_indRational hir (pairs_held 0)
  exact (by decide : (1 : Fin 2) ≠ 0) (h.2 1 (pairs_held 1))

end MathEconLibTest.Matching.CumulativeOfferInvariants
