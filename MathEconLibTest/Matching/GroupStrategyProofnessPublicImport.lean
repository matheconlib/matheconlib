/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
import MathEconLib.Matching

/-!
# Public proposer group strategy-proofness interface

Import only the matching umbrella. Agent and contract types and the report domain remain
arbitrary; the coalitional predicates compare assignments by true preferences, and the singleton
case recovers the unilateral convention with `Function.update`.
-/

open MathEconLib.Matching

variable {B S X : Type*} (Φ : ProposerMechanism B S X)
    (D : Set (SellerPreferenceProfile Φ.seller))

example : Φ.WeakGroupStrategyProofOn D ↔
    ∀ P ∈ D, ∀ T : Set S, T.Nonempty → ∀ P' ∈ D, (∀ s ∉ T, P' s = P s) →
      ¬ ∀ s ∈ T, (P s).lt (Φ.assignment P s) (Φ.assignment P' s) := Iff.rfl

example : Φ.StrongGroupStrategyProofOn D ↔
    ∀ P ∈ D, ∀ T : Set S, ∀ P' ∈ D, (∀ s ∉ T, P' s = P s) →
      ¬ ((∀ s ∈ T, (P s).le (Φ.assignment P s) (Φ.assignment P' s)) ∧
        ∃ s ∈ T, (P s).lt (Φ.assignment P s) (Φ.assignment P' s)) := Iff.rfl

example (P : SellerPreferenceProfile Φ.seller) (s : S) :
    Φ.assignment P s = Market.sellerAssignment Φ.seller (Φ.outcome P) s := rfl

example : Φ.FeasibleOn D ↔ ∀ P ∈ D, Set.InjOn Φ.seller (Φ.outcome P) := Iff.rfl

example (h : Φ.StrongGroupStrategyProofOn D) : Φ.WeakGroupStrategyProofOn D :=
  h.weakGroupStrategyProofOn

example (h : Φ.StrongGroupStrategyProofOn D) {P P' : SellerPreferenceProfile Φ.seller}
    {s : S} (hdev : MathEconLib.Mechanism.IsCoalitionalDeviationOn D {s} P P')
    (hs : Φ.assignment P s = Φ.assignment P' s) :
    Φ.assignment P = Φ.assignment P' :=
  h.assignment_eq_of_unilateral hdev hs

example (h : Φ.StrongGroupStrategyProofOn D) (hfeas : Φ.FeasibleOn D)
    {P P' : SellerPreferenceProfile Φ.seller} {s : S}
    (hdev : MathEconLib.Mechanism.IsCoalitionalDeviationOn D {s} P P')
    (hs : Φ.assignment P s = Φ.assignment P' s) : Φ.outcome P = Φ.outcome P' :=
  h.outcome_eq_of_unilateral hfeas hdev hs

section Unilateral

variable [DecidableEq S]

example : Φ.StrategyProofOn D ↔
    ∀ P ∈ D, ∀ s (r : LinearOrder (Option {x : X // Φ.seller x = s})),
      Function.update P s r ∈ D →
        ¬ (P s).lt (Φ.assignment P s) (Φ.assignment (Function.update P s r) s) := Iff.rfl

example : Φ.StrategyProofOn D ↔
    ∀ P ∈ D, ∀ s, ∀ P' ∈ D, (∀ t ∉ ({s} : Set S), P' t = P t) →
      ¬ (P s).lt (Φ.assignment P s) (Φ.assignment P' s) :=
  ProposerMechanism.strategyProofOn_iff_singleton

example (h : Φ.WeakGroupStrategyProofOn D) : Φ.StrategyProofOn D := h.strategyProofOn

example (h : Φ.StrongGroupStrategyProofOn D) : Φ.StrategyProofOn D := h.strategyProofOn

end Unilateral

example {seller : X → S} {A : Set X} (s : S) :
    Market.sellerAssignment seller A s = none ↔ ∀ x ∈ A, seller x ≠ s :=
  Market.sellerAssignment_eq_none_iff seller A s

example {seller : X → S} {A : Set X} (hA : Set.InjOn seller A) {s : S}
    (x : {x : X // seller x = s}) (hx : (x : X) ∈ A) :
    Market.sellerAssignment seller A s = some x :=
  Market.sellerAssignment_eq_some hA x hx

example {seller : X → S} :
    Set.InjOn (Market.sellerAssignment seller) {A : Set X | Set.InjOn seller A} :=
  Market.sellerAssignment_injOn seller
