/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Matching.RejectionComparison
import Mathlib.Tactic

/-! A one-contract comparison shows why product-order monotonicity
must not be mistaken for inclusion of the chosen contract outcomes. -/

@[expose] public noncomputable section
namespace MathEconLibTest.RejectionComparison

open MathEconLib.Matching MathEconLib.Choice MathEconLibExamples.RejectionComparison
open Function OrderDual

/-- A single-capacity universe: accept the sole contract if enabled. -/
def choose (yes : Bool) : ChoiceFunction Unit where
  toFun Y := if yes then Y else ∅
  choose_subset Y := by
    cases yes <;> simp

/-- The underlying selection map is explicit. -/
theorem choose_eval (yes : Bool) (Y : Set Unit) :
    choose yes Y = if yes then Y else ∅ := rfl

/-- Always-accept rejects nothing. -/
theorem reject_true (Y : Set Unit) : (choose true).rejected Y = ∅ := by
  simp [ChoiceFunction.rejected, choose_eval]

/-- Always-reject rejects exactly the menu. -/
theorem reject_false (Y : Set Unit) : (choose false).rejected Y = Y := by
  simp [ChoiceFunction.rejected, choose_eval]

/-- Both choices satisfy actual substitutability. -/
theorem choose_sub (yes : Bool) : (choose yes).Substitutable := by
  apply (ChoiceFunction.substitutable_iff_monotone_rejected).2
  cases yes
  · intro A B h
    simpa only [reject_false] using h
  · intro A B _
    simp [reject_true]

/-- Both choices satisfy irrelevance of rejected contracts. -/
theorem choose_cons (yes : Bool) : (choose yes).Consistent := by
  intro Y Z h₁ h₂
  cases yes
  · simp [choose_eval]
  · simp [choose_eval] at h₁ ⊢
    exact Set.Subset.antisymm h₂ h₁

/-- Actual native market with one buyer, one seller and one potential
contract. Each of the two agents may accept or reject that contract. -/
def market (b s : Bool) : Market Unit Unit Unit where
  buyer := fun _ => ()
  seller := fun _ => ()
  choiceB := fun _ => choose b
  choiceS := fun _ => choose s
  buyer_eq_of_mem := by
    intro b Y x _
    exact Subsingleton.elim _ _
  seller_eq_of_mem := by
    intro s Y x _
    exact Subsingleton.elim _ _

/-- All four fixture markets satisfy actual substitutability. -/
theorem market_sub (b s : Bool) : (market b s).Substitutable :=
  ⟨fun _ => choose_sub b, fun _ => choose_sub s⟩

/-- All four fixture markets satisfy IRC. -/
theorem market_cons (b s : Bool) : (market b s).Consistent :=
  ⟨fun _ => choose_cons b, fun _ => choose_cons s⟩

/-- Both accept to only buyer accepts is an opposed rejection change. -/
theorem accept_to_seller_reject :
    OpposedRejections (market true true) (market true false) := by
  constructor
  · intro x Y
    change (choose true).rejected Y ⊆ (choose true).rejected Y
    exact Set.Subset.rfl
  · intro x Y
    change (choose true).rejected Y ⊆ (choose false).rejected Y
    rw [reject_true, reject_false]
    exact Set.empty_subset _

/-- Only seller accepts to both accept is also an opposed rejection change. -/
theorem buyer_reject_to_accept :
    OpposedRejections (market false true) (market true true) := by
  constructor
  · intro x Y
    change (choose true).rejected Y ⊆ (choose false).rejected Y
    rw [reject_true, reject_false]
    exact Set.empty_subset _
  · intro x Y
    change (choose true).rejected Y ⊆ (choose true).rejected Y
    exact Set.Subset.rfl

/-- The actual operator has a constant availability state in each fixture. -/
def availability (b s : Bool) : Set Unit × (Set Unit)ᵒᵈ :=
  (if b then Set.univ else ∅, toDual (if s then Set.univ else ∅))

/-- One update reaches that state, independently of the initial state. -/
theorem operator_constant (b s : Bool) (p : Set Unit × (Set Unit)ᵒᵈ) :
    (market b s).deferredAcceptanceOperator p = availability b s := by
  have hb : (market b s).toSellers (ofDual p.2) = if b then Set.univ else ∅ := by
    ext x
    change x ∈ choose b (insert x (ofDual p.2)) ↔ _
    rw [choose_eval]
    cases b <;> simp
  have hs : (market b s).toBuyers p.1 = if s then Set.univ else ∅ := by
    ext x
    change x ∈ choose s (insert x p.1) ↔ _
    rw [choose_eval]
    cases s <;> simp
  simp only [Market.deferredAcceptanceOperator, availability, hb, hs]

/-- Both greatest and least fixed points are exactly the constant
availability state. This invokes the native fixed-point endpoints. -/
theorem endpoints_eq_availability (b s : Bool) :
    OrderHom.gfp ((market b s).deferredAcceptanceOrderHom (market_sub b s)) =
      availability b s ∧
    OrderHom.lfp ((market b s).deferredAcceptanceOrderHom (market_sub b s)) =
      availability b s := by
  have hg := (market b s).isFixedPt_gfp_deferredAcceptanceOrderHom (market_sub b s)
  have hl := (market b s).isFixedPt_lfp_deferredAcceptanceOrderHom (market_sub b s)
  change (market b s).deferredAcceptanceOperator _ = _ at hg hl
  rw [operator_constant] at hg hl
  exact ⟨hg.symm, hl.symm⟩

/-- Both accepting creates the single actual stable contract outcome. -/
theorem both_accept_outcome :
    (market true true).sellerOptimal (market_sub true true) (market_cons true true) =
      Set.univ := by
  simp [Market.sellerOptimal, (endpoints_eq_availability true true).1,
    Market.outcomeOf, availability]

/-- Seller rejecting makes the actual stable outcome empty. -/
theorem seller_reject_outcome :
    (market true false).sellerOptimal (market_sub true false) (market_cons true false) =
      ∅ := by
  simp [Market.sellerOptimal, (endpoints_eq_availability true false).1,
    Market.outcomeOf, availability]

/-- Buyer rejecting also makes the actual stable outcome empty. -/
theorem buyer_reject_outcome :
    (market false true).sellerOptimal (market_sub false true) (market_cons false true) =
      ∅ := by
  simp [Market.sellerOptimal, (endpoints_eq_availability false true).1,
    Market.outcomeOf, availability]

/-- The greatest fixed-point state increases, yet the outcome strictly
shrinks. Thus a monotone outcome-inclusion claim is false. -/
theorem ordered_but_outcome_drops :
    OrderHom.gfp ((market true true).deferredAcceptanceOrderHom (market_sub true true)) ≤
      OrderHom.gfp ((market true false).deferredAcceptanceOrderHom (market_sub true false)) ∧
    ¬ (market true true).sellerOptimal (market_sub true true) (market_cons true true) ⊆
      (market true false).sellerOptimal (market_sub true false) (market_cons true false) := by
  refine ⟨(endpoints_compare _ _ accept_to_seller_reject _ _).2, ?_⟩
  rw [both_accept_outcome, seller_reject_outcome]
  intro h
  exact h (Set.mem_univ ())

/-- The greatest fixed-point state also increases in the second
comparison, yet the outcome grows. Reverse inclusion is false too. -/
theorem ordered_but_outcome_grows :
    OrderHom.gfp ((market false true).deferredAcceptanceOrderHom (market_sub false true)) ≤
      OrderHom.gfp ((market true true).deferredAcceptanceOrderHom (market_sub true true)) ∧
    ¬ (market true true).sellerOptimal (market_sub true true) (market_cons true true) ⊆
      (market false true).sellerOptimal (market_sub false true) (market_cons false true) := by
  refine ⟨(endpoints_compare _ _ buyer_reject_to_accept _ _).2, ?_⟩
  rw [both_accept_outcome, buyer_reject_outcome]
  intro h
  exact h (Set.mem_univ ())

end MathEconLibTest.RejectionComparison
