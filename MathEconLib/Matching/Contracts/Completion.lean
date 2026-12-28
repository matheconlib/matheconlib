/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import MathEconLib.Matching.Contracts.ManyToOne
public import MathEconLib.Matching.Contracts.WeakSubstitutes
public import MathEconLib.Matching.Contracts.StableFixedPoints

/-!
# Stable outcomes from substitutable completions

To show the existence of stable outcomes under IRC–substitutable completability, we
replace each buyer choice function by a substitutable completion satisfying the IRC
condition, leaving seller choices and contract assignments unchanged. Support of
the completed choices follows from the existing choice-level support theorem.

Completions in principle may choose infeasible sets containing multiple contracts
with a given seller; seller unit demand nevertheless makes every individually
rational outcome feasible, so original and completed choices agree at any
individually rational outcome.

To transfer stability from a completed market, suppose a set of new contracts
blocks the original outcome. If a completed buyer takes any of these contracts
alongside the outcome, substitutability on both sides gives a singleton block.
Thus completed buyers choose only incumbent contracts from the enlarged menu.
These choices are feasible, so the original choices agree there, contradicting
the proposed block. This uses unit-demand substitutable sellers. Neither the
original nor the completed buyers need IRC for transfer.

The transfer and completion-based existence results allow arbitrary contract
and agent types. The existence argument uses IRC to obtain stability in the
completed market. The unilateral-substitutability corollary uses finite-valued
buyer choices. A finite-contract specialization follows. No law of aggregate
demand hypothesis is required.

Outcome-independence and comparison with cumulative offer outcomes remain separate
results in issues #138–139.

## References

John William Hatfield and Scott Duke Kominers (2025), *The theory of matching
with contracts*, Handbook of the Economics of Matching 2, 409–487,
§6.1, Theorems 6.1–6.2, pp. 471–472.
https://doi.org/10.1016/bs.hesmat.2025.10.005.
The source assumes IRC throughout. The transfer lemma below separates the
hypotheses needed to transfer a given outcome from those used for existence.
-/

@[expose] public section

namespace MathEconLib.Matching

open MathEconLib.Choice

namespace Market

variable {B S X : Type*} (M : Market B S X)

/-- Replace buyer choices by specified substitutable completions. Seller
choices and both contract-assignment maps are preserved. -/
def withBuyerCompletions (D : B → ChoiceFunction X)
    (hcomp : ∀ b, (M.choiceB b).IsCompletionOf M.seller (D b))
    (hsub : ∀ b, (D b).Substitutable) : Market B S X where
  buyer := M.buyer
  seller := M.seller
  choiceB := D
  choiceS := M.choiceS
  buyer_eq_of_mem := fun {b _ _} hx =>
    M.buyer_eq_of_mem_completion (hcomp b) (hsub b) hx
  seller_eq_of_mem := M.seller_eq_of_mem

variable (D : B → ChoiceFunction X)
    (hcomp : ∀ b, (M.choiceB b).IsCompletionOf M.seller (D b))
    (hsub : ∀ b, (D b).Substitutable)

/-- Market-level individual rationality under original and completed choice
functions coincides on feasible outcomes.
No IRC or substitutability hypotheses are used. -/
theorem indRational_withBuyerCompletions_iff {A : Set X}
    (hA : M.ManyToOneFeasible A) :
    (M.withBuyerCompletions D hcomp hsub).IndRational A ↔ M.IndRational A := by
  have heq : ∀ b, D b A = M.choiceB b A :=
    fun b => (hcomp b).eq_of_injOn_menu hA
  change ((∀ b, D b A = M.buyerSide b A) ∧
    ∀ s, M.choiceS s A = M.sellerSide s A) ↔ _
  simp only [heq, IndRational]

/-- A substitutable buyer completion cannot add stable outcomes when sellers are
unit-demand and substitutable. Neither original nor completed choices need IRC. -/
theorem stable_of_withBuyerCompletions_of_sellers_substitutable
    (hunit : M.SellersUnitDemand) (hSsub : ∀ s, (M.choiceS s).Substitutable)
    {A : Set X} (hA : (M.withBuyerCompletions D hcomp hsub).Stable A) : M.Stable A := by
  let N := M.withBuyerCompletions D hcomp hsub
  have hfeas : Set.InjOn M.seller A := hA.manyToOneFeasible N hunit
  refine ⟨(M.indRational_withBuyerCompletions_iff D hcomp hsub hfeas).mp hA.1, ?_⟩
  rintro Z ⟨⟨z, hz⟩, hdisj, hB, hS⟩
  -- A new contract chosen by a completed buyer would block by itself.
  have hkeep (b : B) : D b (A ∪ Z) ⊆ A := by
    intro x hx
    rcases (D b).choose_subset _ hx with hxA | hxZ
    · exact hxA
    have hmenu : insert x A ⊆ A ∪ Z :=
      Set.insert_subset_iff.mpr ⟨Or.inr hxZ, Set.subset_union_left⟩
    apply N.not_blocking_singleton hA
    · change x ∈ D (M.buyer x) (insert x A)
      rw [show M.buyer x = b from N.buyer_eq_of_mem (b := b) (Y := A ∪ Z) hx]
      exact (hsub b).mem_of_subset hmenu hx (Set.mem_insert _ _)
    · exact (hSsub (M.seller x)).mem_of_subset hmenu
        (hS (M.seller x) ⟨hxZ, rfl⟩) (Set.mem_insert _ _)
  -- The completed choice is now feasible, so the original buyer agrees.
  have hzB : z ∈ M.choiceB (M.buyer z) (A ∪ Z) := hB (M.buyer z) ⟨hz, rfl⟩
  rw [← (hcomp (M.buyer z)).eq_of_injOn (hfeas.mono (hkeep (M.buyer z)))] at hzB
  exact Set.disjoint_left.mp hdisj hz (hkeep _ hzB)

/-- Transfer under the standing IRC hypotheses. Seller IRC supplies seller
substitutability, and the stronger transfer theorem needs no buyer IRC. -/
theorem stable_of_withBuyerCompletions
    (hunit : M.SellersUnitDemand) (hcons : M.Consistent)
    (hDcons : ∀ b, (D b).Consistent) {A : Set X}
    (hA : (M.withBuyerCompletions D hcomp hsub).Stable A) : M.Stable A := by
  let N := M.withBuyerCompletions D hcomp hsub
  have hNcons : N.Consistent := ⟨hDcons, hcons.2⟩
  exact M.stable_of_withBuyerCompletions_of_sellers_substitutable D hcomp hsub hunit
    (hunit.substitutable N hNcons.2) hA

omit D hcomp hsub in
/-- Consistent choices with unit-demand sellers admit a feasible stable outcome
whenever each buyer's choice function has a substitutable completion satisfying
IRC. -/
theorem exists_stable_of_buyerCompletions
    (hunit : M.SellersUnitDemand) (hcons : M.Consistent)
    (hcomp : M.BuyersHaveConsistentSubstitutableCompletions) :
    ∃ A : Set X, M.Stable A ∧ M.ManyToOneFeasible A := by
  classical
  choose D hDcomp hDsub hDcons using hcomp
  let N := M.withBuyerCompletions D hDcomp hDsub
  obtain ⟨A, hA⟩ := N.exists_stable
    ⟨hDsub, hunit.substitutable M hcons.2⟩ ⟨hDcons, hcons.2⟩
  exact ⟨A, M.stable_of_withBuyerCompletions D hDcomp hDsub hunit hcons hDcons hA,
    hA.manyToOneFeasible N hunit⟩

omit D hcomp hsub in
/-- Finite-valued unilateral substitutability on the accepting side gives stable
outcomes under IRC and unit-demand sellers. Agent and contract types may be
infinite. -/
theorem exists_stable_of_buyersUnilaterallySubstitutable_of_finiteValued
    (hunit : M.SellersUnitDemand) (hcons : M.Consistent)
    (hfeas : M.BuyersCounterpartyFeasible)
    (hUS : M.BuyersUnilaterallySubstitutable)
    (hfinite : ∀ b, (M.choiceB b).FiniteValued) :
    ∃ A : Set X, M.Stable A ∧ M.ManyToOneFeasible A :=
  M.exists_stable_of_buyerCompletions hunit hcons
    (M.buyersHaveConsistentSubstitutableCompletions_of_unilaterallySubstitutable_of_finiteValued
      hUS hcons.1 hfeas hfinite)

omit D hcomp hsub in
/-- Finite-contract specialization of stable outcome existence under unilateral
substitutability and IRC. No law of aggregate demand is assumed. -/
theorem exists_stable_of_buyersUnilaterallySubstitutable [Finite X]
    (hunit : M.SellersUnitDemand) (hcons : M.Consistent)
    (hfeas : M.BuyersCounterpartyFeasible)
    (hUS : M.BuyersUnilaterallySubstitutable) :
    ∃ A : Set X, M.Stable A ∧ M.ManyToOneFeasible A :=
  M.exists_stable_of_buyersUnilaterallySubstitutable_of_finiteValued
    hunit hcons hfeas hUS (fun _ _ => Set.toFinite _)

end Market

end MathEconLib.Matching
