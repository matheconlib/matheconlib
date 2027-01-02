/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import MathEconLib.Matching
public import MathEconLibTest.Choice.CompletionCounterexamples

/-!
# Completion-transfer regression checks

These tests use the public matching import and the three-contract completion
counterexample. The original buyer fails unilateral substitutability, and the completed
choice need not contain the original choice. Seller `false` ranks `a` above `b`, and
seller `true` accepts `c`. The tests use seller irrelevance of rejected
contracts (IRC) for existence and seller substitutability for transfer of the
explicit stable outcome `{a, c}`. A second market checks that the same seller
can sign one contract with each of two buyers. The final example shows why
two contracts with the same buyer can break transfer.
-/

@[expose] public section

namespace MathEconLibTest.Matching.Completion

open MathEconLib.Choice MathEconLib.Matching
open ChoiceFunction.Counterexamples.Completion
open Contract

/-- Seller `false` chooses `a` in preference to `b`. Seller `true` chooses `c` if offered. -/
def sellerChoice (s : Bool) : ChoiceFunction Contract where
  toFun Y := {x | match x with
    | a => s = false ∧ a ∈ Y
    | b => s = false ∧ b ∈ Y ∧ a ∉ Y
    | c => s = true ∧ c ∈ Y}
  choose_subset Y x hx := by
    cases x with
    | a => exact hx.2
    | b => exact hx.2.1
    | c => exact hx.2

/-- Only seller `false` chooses `a`, and does so whenever it is available. -/
@[simp] theorem mem_sellerChoice_a {s : Bool} {Y : Set Contract} :
    a ∈ sellerChoice s Y ↔ s = false ∧ a ∈ Y := Iff.rfl

/-- Seller `false` chooses `b` exactly when offered without `a`. Seller `true` never does. -/
@[simp] theorem mem_sellerChoice_b {s : Bool} {Y : Set Contract} :
    b ∈ sellerChoice s Y ↔ s = false ∧ b ∈ Y ∧ a ∉ Y := Iff.rfl

/-- Only seller `true` chooses `c`, and does so whenever it is available. -/
@[simp] theorem mem_sellerChoice_c {s : Bool} {Y : Set Contract} :
    c ∈ sellerChoice s Y ↔ s = true ∧ c ∈ Y := Iff.rfl

/-- Each seller chooses at most one contract. -/
theorem sellerChoice_unitDemand (s : Bool) : (sellerChoice s).UnitDemand := by
  intro Y x hx y hy
  cases x <;> cases y <;> simp_all

/-- Deleting rejected offers leaves each seller's choice unchanged. -/
theorem sellerChoice_consistent (s : Bool) : (sellerChoice s).Consistent := by
  intro Y Z hCY hZY
  have ha := @hCY a
  have hb := @hCY b
  have hc := @hCY c
  have hza := @hZY a
  have hzb := @hZY b
  have hzc := @hZY c
  simp only [mem_sellerChoice_a, mem_sellerChoice_b, mem_sellerChoice_c] at ha hb hc
  clear hCY hZY
  ext x
  cases x <;> simp only [mem_sellerChoice_a, mem_sellerChoice_b, mem_sellerChoice_c] <;> tauto

/-- Pair the original buyer from the completion counterexample with the two sellers. -/
def market : Market Unit Bool Contract where
  buyer := fun _ => ()
  seller := counterparty
  choiceB := fun _ => original
  choiceS := sellerChoice
  buyer_eq_of_mem := by intros; exact Subsingleton.elim _ _
  seller_eq_of_mem := by
    intro s Y x hx
    cases x <;> exact hx.1.symm

/-- The two sellers in the example satisfy unit demand. -/
theorem market_unitDemand : market.SellersUnitDemand := sellerChoice_unitDemand

private theorem market_sellers_substitutable : ∀ s, (market.choiceS s).Substitutable :=
  market_unitDemand.substitutable market sellerChoice_consistent

/-- Apply the existence reduction to a buyer that fails unilateral substitutability. -/
theorem exists_stable :
    ∃ A : Set Contract, market.Stable A ∧ market.ManyToOneFeasible A :=
  market.exists_stable_of_buyerCompletions market_unitDemand sellerChoice_consistent
    (fun _ => original_hasConsistentSubstitutableCompletion)

/-- The buyer violates the unilateral substitutability required by the corollary. -/
example : ¬ market.BuyersUnilaterallySubstitutable :=
  fun h => original_not_unilaterallySubstitutable (h ())

/-- The completion drops `c` from the grand-menu choice, so the transfer example
also tests the case where completion fails to enlarge choices pointwise. -/
example : ¬ original ≤ completed := completed_not_enlargement

/-- Every stable assignment of this completed market transfers to the original one. -/
example {A : Set Contract}
    (hA : (market.withBuyerCompletions (fun _ => completed)
      (fun _ => isCompletionOf) (fun _ => completed_substitutable)).Stable A) :
    market.Stable A :=
  market.stable_of_withBuyerCompletions (fun _ => completed)
    (fun _ => isCompletionOf) (fun _ => completed_substitutable)
    market_unitDemand market_sellers_substitutable hA

/-- The assignment `{a, c}` is stable in the completed market. Each seller obtains
their preferred contract. -/
theorem stable_completed_ac :
    (market.withBuyerCompletions (fun _ => completed)
      (fun _ => isCompletionOf) (fun _ => completed_substitutable)).Stable {a, c} := by
  let N := market.withBuyerCompletions (fun _ => completed)
    (fun _ => isCompletionOf) (fun _ => completed_substitutable)
  apply Market.PairwiseStable.stable_of_substitutable N
    ⟨fun _ => completed_substitutable, market_sellers_substitutable⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro b
    ext x
    cases x <;> simp [N, market, Market.withBuyerCompletions, Market.buyerSide]
  · intro s
    ext x
    cases s <;> cases x <;>
      simp [N, market, Market.withBuyerCompletions, Market.sellerSide,
        counterparty]
  · intro z
    rw [N.blocks_singleton_iff]
    cases z <;>
      simp [N, market, Market.withBuyerCompletions, counterparty]

/-- Transfer the explicit two-seller outcome to the non-substitutable market. -/
theorem stable_ac : market.Stable {a, c} :=
  market.stable_of_withBuyerCompletions (fun _ => completed)
    (fun _ => isCompletionOf) (fun _ => completed_substitutable)
    market_unitDemand market_sellers_substitutable stable_completed_ac

/-- On a finite contract type, strict seller preferences supply the unit demand
and seller IRC needed for existence. The buyer hypotheses omit original buyer IRC. -/
example {B S X : Type*} [Finite X] (buyer : X → B) (seller : X → S)
    (C : B → ChoiceFunction X)
    (hsupport : ∀ ⦃b Y x⦄, x ∈ C b Y → buyer x = b)
    (pref : ∀ s, LinearOrder (Option {x : X // seller x = s}))
    (hcomp : ∀ b, (C b).HasConsistentSubstitutableCompletion seller) :
    ∃ A, (Market.ofSellerPreferences buyer seller C hsupport pref).Stable A ∧
      Set.InjOn seller A := by
  apply Market.exists_stable_of_buyerCompletions
    (Market.ofSellerPreferences buyer seller C hsupport pref)
  · exact Market.sellersUnitDemand_ofSellerPreferences buyer seller C hsupport pref
  · exact Market.consistent_choiceS_ofSellerPreferences buyer seller C hsupport pref
  · exact hcomp

/-! ## A seller serving two buyers -/

/-- Each buyer accepts its own contract and the sole seller accepts both. -/
def sharedSeller : Market Bool Unit Bool where
  buyer := id
  seller := fun _ ↦ ()
  choiceB b := ⟨fun Y ↦ {x ∈ Y | x = b}, fun _ _ hx ↦ hx.1⟩
  choiceS _ := ⟨id, fun _ ↦ Set.Subset.rfl⟩
  buyer_eq_of_mem := by intro _ _ _ hx; exact hx.2
  seller_eq_of_mem := by intro s _ _ _; cases s; rfl

/-- Both contracts transfer, even though the seller signs twice. -/
theorem sharedSeller_transfer :
    sharedSeller.Stable Set.univ ∧ ¬sharedSeller.ManyToOneFeasible Set.univ := by
  have hB (b : Bool) : (sharedSeller.choiceB b).Substitutable := by
    apply ChoiceFunction.substitutable_iff_chernoff.mpr
    intro U V _ x hx
    exact ⟨hx.2, hx.1.2⟩
  have hS (s : Unit) : (sharedSeller.choiceS s).Substitutable := by
    apply ChoiceFunction.substitutable_iff_chernoff.mpr
    intro U V _ x hx
    exact hx.2
  have hPair : sharedSeller.OneContractPerPair Set.univ := by
    intro b x hx y hy _
    exact hx.2.trans hy.2.symm
  refine ⟨sharedSeller.stable_of_withBuyerCompletions_of_oneContractPerPair
    sharedSeller.choiceB
    (fun b ↦ ChoiceFunction.isCompletionOf_refl _ (sharedSeller.choiceB b)) hB hS hPair ?_, ?_⟩
  · refine ⟨⟨fun _ ↦ rfl, ?_⟩, ?_⟩
    · intro s
      cases s
      ext x
      exact ⟨fun hx ↦ ⟨hx, rfl⟩, fun hx ↦ hx.1⟩
    · rintro Z ⟨⟨z, hz⟩, hd, _, _⟩
      exact Set.disjoint_left.mp hd hz (Set.mem_univ z)
  · intro h
    exact Bool.false_ne_true (h (Set.mem_univ false) (Set.mem_univ true) rfl)

example {B S X : Type*} (M : Market B S X)
    (hS : ∀ s, (M.choiceS s).Substitutable) (hIRC : ∀ s, (M.choiceS s).Consistent)
    (hf : ∀ s Y, Set.InjOn M.buyer (M.choiceS s Y))
    (hC : M.BuyersHaveConsistentSubstitutableCompletions) :
    ∃ A, M.Stable A ∧ M.OneContractPerPair A :=
  M.exists_stable_of_buyerCompletions_of_sellerFeasibility hS hIRC hf hC

/-! ## Repeated contracts with one buyer -/

/-- The seller accepts both terms. The buyer prefers `false` and accepts
`true` only in its absence. -/
def samePair : Market Unit Unit Bool where
  buyer _ := ()
  seller _ := ()
  choiceB _ := ⟨fun Y ↦ {x ∈ Y | x = true → false ∉ Y}, fun _ _ hx ↦ hx.1⟩
  choiceS _ := ⟨id, fun _ ↦ Set.Subset.rfl⟩
  buyer_eq_of_mem := by intro b _ _ _; cases b; rfl
  seller_eq_of_mem := by intro s _ _ _; cases s; rfl

private def takeBoth (_ : Unit) : ChoiceFunction Bool := ⟨id, fun _ ↦ Set.Subset.rfl⟩

private theorem takeBoth_completes (b : Unit) :
    (samePair.choiceB b).IsCompletionOf samePair.seller (takeBoth b) := by
  intro Y
  by_cases h : false ∈ Y ∧ true ∈ Y
  · exact Or.inr ⟨false, h.1, true, h.2, Bool.false_ne_true, rfl⟩
  · left
    apply Set.Subset.antisymm _ ((samePair.choiceB b).choose_subset Y)
    intro x hx
    exact ⟨hx, fun he hf ↦ h ⟨hf, he ▸ (show x ∈ Y from hx)⟩⟩

private theorem takeBoth_sub (b : Unit) : (takeBoth b).Substitutable := by
  apply ChoiceFunction.substitutable_iff_chernoff.mpr
  intro U V _ x hx
  exact hx.2

-- Seller and completed buyer are substitutable. Signing both terms is stable
-- after completion but violates the original buyer's individual rationality.
example : (∀ s, (samePair.choiceS s).Substitutable) ∧
    (samePair.withBuyerCompletions takeBoth takeBoth_completes takeBoth_sub).Stable Set.univ ∧
    ¬samePair.OneContractPerPair Set.univ ∧ ¬samePair.IndRational Set.univ := by
  refine ⟨takeBoth_sub, ⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro b
    cases b
    ext x
    exact ⟨fun hx ↦ ⟨hx, rfl⟩, fun hx ↦ hx.1⟩
  · intro s
    cases s
    ext x
    exact ⟨fun hx ↦ ⟨hx, rfl⟩, fun hx ↦ hx.1⟩
  · rintro Z ⟨⟨z, hz⟩, hd, _, _⟩
    exact Set.disjoint_left.mp hd hz (Set.mem_univ z)
  · intro h
    apply Bool.false_ne_true
    exact h () ⟨Set.mem_univ false, rfl⟩ ⟨Set.mem_univ true, rfl⟩ rfl
  · intro h
    have ht : true ∈ samePair.choiceB () Set.univ := by
      rw [h.1 ()]
      exact ⟨Set.mem_univ _, rfl⟩
    exact ht.2 rfl (Set.mem_univ _)

#print axioms Market.stable_of_withBuyerCompletions_of_oneContractPerPair
#print axioms Market.exists_stable_of_buyerCompletions_of_sellerFeasibility
#print axioms Market.stable_of_withBuyerCompletions_of_feasible
#print axioms Market.stable_of_withBuyerCompletions
#print axioms Market.exists_stable_of_buyerCompletions
#print axioms Market.exists_stable_of_buyersUnilaterallySubstitutable_of_finiteValued
#print axioms Market.exists_stable_of_buyersUnilaterallySubstitutable
#print axioms exists_stable
#print axioms stable_ac

end MathEconLibTest.Matching.Completion
