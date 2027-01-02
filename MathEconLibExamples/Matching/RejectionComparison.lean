/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Matching.Contracts.FixedPointConvergence
import Mathlib.Tactic

/-!
# Comparative deferred acceptance under opposed rejection changes

Scott Duke Kominers's native contracts operator uses seller availability
in ordinary inclusion order and buyer availability in reverse inclusion
order. Substitutability is precisely monotone rejection, and the existing
operator is monotone. The native finite convergence and classical
Gale–Shapley correspondence are not reproved here.

This comparative-statics client compares two markets on the same contract
carrier. Buyers weakly reduce their rejected sets and sellers weakly
enlarge theirs. This gives the precise opposed coordinate inequalities
and hence ordered rounds and terminal states by the existing Knaster–
Tarski order-homomorphism API. Actual outcomes are intersections of the
two availability coordinates and need not be inclusion ordered across
different markets. No preference comparison across changing utilities
or generic classical rejection-history monotonicity is asserted.
-/

@[expose] public noncomputable section
namespace MathEconLibExamples.RejectionComparison

open MathEconLib.Matching MathEconLib.Choice Function OrderDual

variable {B S X : Type*}

/-- Opposed pointwise rejection changes from an old to a new market,
compared at a given contract's actual buyer and seller in each market. -/
def OpposedRejections (M N : Market B S X) : Prop :=
  (∀ x Y, (N.choiceB (N.buyer x)).rejected Y ⊆ (M.choiceB (M.buyer x)).rejected Y) ∧
    ∀ x Y, (M.choiceS (M.seller x)).rejected Y ⊆ (N.choiceS (N.seller x)).rejected Y

/-- Cross-market rejection changes translate to the two native
availability inequalities, with opposite directions. -/
theorem availability_compare (M N : Market B S X) (h : OpposedRejections M N) :
    (∀ Y, M.toSellers Y ⊆ N.toSellers Y) ∧
      ∀ Y, N.toBuyers Y ⊆ M.toBuyers Y := by
  constructor
  · intro Y x hx
    change x ∈ M.choiceB (M.buyer x) (insert x Y) at hx
    change x ∈ N.choiceB (N.buyer x) (insert x Y)
    by_contra hn
    have hr : x ∈ (N.choiceB (N.buyer x)).rejected (insert x Y) :=
      ⟨Set.mem_insert _ _, hn⟩
    exact (h.1 x (insert x Y) hr).2 hx
  · intro Y x hx
    change x ∈ N.choiceS (N.seller x) (insert x Y) at hx
    change x ∈ M.choiceS (M.seller x) (insert x Y)
    by_contra hm
    have hr : x ∈ (M.choiceS (M.seller x)).rejected (insert x Y) :=
      ⟨Set.mem_insert _ _, hm⟩
    exact (h.2 x (insert x Y) hr).2 hx

/-- The actual contracts deferred-acceptance operators are pointwise
ordered in the native product with its dual second coordinate. -/
theorem operator_compare (M N : Market B S X) (h : OpposedRejections M N)
    (p : Set X × (Set X)ᵒᵈ) :
    M.deferredAcceptanceOperator p ≤ N.deferredAcceptanceOperator p := by
  exact ⟨(availability_compare M N h).1 (ofDual p.2),
    (availability_compare M N h).2 p.1⟩

/-- Under substitutability the order-homomorphism comparison is inherited
directly from the rejection comparison. -/
theorem orderHom_compare (M N : Market B S X) (h : OpposedRejections M N)
    (hM : M.Substitutable) (hN : N.Substitutable) :
    M.deferredAcceptanceOrderHom hM ≤ N.deferredAcceptanceOrderHom hN :=
  operator_compare M N h

/-- Every simultaneous round preserves the opposed comparison for
ordered initial availability states. This does not compare raw
classical proposal histories or numbers of rounds. -/
theorem round_compare (M N : Market B S X) (h : OpposedRejections M N)
    (hM : M.Substitutable) (p q : Set X × (Set X)ᵒᵈ) (hpq : p ≤ q) (n : ℕ) :
    M.deferredAcceptanceOperator^[n] p ≤ N.deferredAcceptanceOperator^[n] q := by
  induction n with
  | zero => exact hpq
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (M.monotone_deferredAcceptanceOperator hM ih).trans
      (operator_compare M N h _)

/-- Both extremal fixed points respond in the same product-order
direction. The complete-lattice result needs no finite contract set;
this is the existing Mathlib Tarski operator applied to actual markets. -/
theorem endpoints_compare (M N : Market B S X) (h : OpposedRejections M N)
    (hM : M.Substitutable) (hN : N.Substitutable) :
    OrderHom.lfp (M.deferredAcceptanceOrderHom hM) ≤
      OrderHom.lfp (N.deferredAcceptanceOrderHom hN) ∧
    OrderHom.gfp (M.deferredAcceptanceOrderHom hM) ≤
      OrderHom.gfp (N.deferredAcceptanceOrderHom hN) :=
  ⟨OrderHom.lfp.monotone (orderHom_compare M N h hM hN),
    OrderHom.gfp.monotone (orderHom_compare M N h hM hN)⟩

/-- On a finite contract carrier the seller-proposing algorithms reach
their extremal states, and those actual terminal states are ordered.
The two markets need not stabilize after the same number of rounds. -/
theorem finite_seller_terminal_compare (M N : Market B S X) (h : OpposedRejections M N)
    (hM : M.Substitutable) (hN : N.Substitutable) [Finite X] :
    ∃ n m : ℕ,
      M.deferredAcceptanceOperator^[n] (Set.univ, toDual (∅ : Set X)) =
        OrderHom.gfp (M.deferredAcceptanceOrderHom hM) ∧
      N.deferredAcceptanceOperator^[m] (Set.univ, toDual (∅ : Set X)) =
        OrderHom.gfp (N.deferredAcceptanceOrderHom hN) ∧
      M.deferredAcceptanceOperator^[n] (Set.univ, toDual (∅ : Set X)) ≤
        N.deferredAcceptanceOperator^[m] (Set.univ, toDual (∅ : Set X)) := by
  obtain ⟨n, hn⟩ := M.exists_iterate_deferredAcceptanceOperator_top hM
  obtain ⟨m, hm⟩ := N.exists_iterate_deferredAcceptanceOperator_top hN
  refine ⟨n, m, hn, hm, ?_⟩
  rw [hn, hm]
  exact (endpoints_compare M N h hM hN).2

/-- The buyer-proposing finite algorithm has the analogous ordered
terminal comparison at the least fixed points. -/
theorem finite_buyer_terminal_compare (M N : Market B S X) (h : OpposedRejections M N)
    (hM : M.Substitutable) (hN : N.Substitutable) [Finite X] :
    ∃ n m : ℕ,
      M.deferredAcceptanceOperator^[n] (∅, toDual (Set.univ : Set X)) =
        OrderHom.lfp (M.deferredAcceptanceOrderHom hM) ∧
      N.deferredAcceptanceOperator^[m] (∅, toDual (Set.univ : Set X)) =
        OrderHom.lfp (N.deferredAcceptanceOrderHom hN) ∧
      M.deferredAcceptanceOperator^[n] (∅, toDual (Set.univ : Set X)) ≤
        N.deferredAcceptanceOperator^[m] (∅, toDual (Set.univ : Set X)) := by
  obtain ⟨n, hn⟩ := M.exists_iterate_deferredAcceptanceOperator_bot hM
  obtain ⟨m, hm⟩ := N.exists_iterate_deferredAcceptanceOperator_bot hN
  refine ⟨n, m, hn, hm, ?_⟩
  rw [hn, hm]
  exact (endpoints_compare M N h hM hN).1

end MathEconLibExamples.RejectionComparison
