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

A buyer completion must agree with the original buyer whenever the completed choice
contains at most one contract per seller. It may otherwise choose several contracts
with the same seller. Seller unit demand makes every individually rational assignment
feasible. At a feasible assignment the original and completed choices coincide.

Replacing the buyer rules by substitutable completions preserves the contract endpoints
and seller choices. Substitutability of each completion ensures that the completed buyer
chooses only its own contracts.

Suppose a feasible assignment is stable in the completed market and a set of
new contracts blocks it in the original market. If a completed buyer takes any new
contract from the enlarged menu, substitutability on both sides gives a singleton
block in the completed market. Thus each completed buyer takes only incumbent
contracts. The completed choices are then feasible, so the original buyers make
the same choices, contradicting the proposed block.

This transfer uses substitutable sellers and feasibility of the stable assignment.
Seller unit demand guarantees the latter. Transfer requires no irrelevance of rejected
contracts (IRC). For existence, IRC of sellers and completed buyers
yields a stable outcome in the completed market. Both arguments allow arbitrary
agent and contract types. The unilateral-substitutability corollaries use
finite-valued buyer choices and include the finite-contract case. No law of
aggregate demand is required.

Independence of the selected proposer-side outcome from the completion and agreement
with the cumulative offer outcome are separate questions tracked in issues #138 and #139.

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

/-- Replace each buyer rule by a substitutable completion, keeping both contract
endpoints and all seller choices. Substitutability ensures that each completed buyer
chooses only contracts assigned to it. -/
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

/-- On a feasible outcome individual rationality is the same in both markets.
Substitutability is used to construct `withBuyerCompletions`. The equivalence itself
follows from agreement on feasible menus and the unchanged seller choices. -/
theorem indRational_withBuyerCompletions_iff {A : Set X}
    (hA : M.ManyToOneFeasible A) :
    (M.withBuyerCompletions D hcomp hsub).IndRational A ↔ M.IndRational A := by
  have heq : ∀ b, D b A = M.choiceB b A :=
    fun b => (hcomp b).eq_of_injOn_menu hA
  change ((∀ b, D b A = M.buyerSide b A) ∧
    ∀ s, M.choiceS s A = M.sellerSide s A) ↔ _
  simp only [heq, IndRational]

/-- A feasible stable outcome of the completed market is stable in the original
market when sellers are substitutable. Feasibility is needed only for this outcome.
Sellers may choose several contracts on other menus. No IRC is required. -/
theorem stable_of_withBuyerCompletions_of_feasible
    (hSsub : ∀ s, (M.choiceS s).Substitutable) {A : Set X} (hfeas : M.ManyToOneFeasible A)
    (hA : (M.withBuyerCompletions D hcomp hsub).Stable A) : M.Stable A := by
  let N := M.withBuyerCompletions D hcomp hsub
  change Set.InjOn M.seller A at hfeas
  refine ⟨(M.indRational_withBuyerCompletions_iff D hcomp hsub hfeas).mp hA.1, ?_⟩
  rintro Z ⟨⟨z, hz⟩, hdisj, hB, hS⟩
  -- A new contract chosen by a completed buyer would block by itself.
  have hkeep (b : B) : D b (A ∪ Z) ⊆ A := by
    intro x hx
    rcases (D b).choose_subset _ hx with hxA | hxZ
    · exact hxA
    have hmenu : insert x A ⊆ A ∪ Z :=
      Set.insert_subset_iff.mpr ⟨Or.inr hxZ, Set.subset_union_left⟩
    exact N.mem_of_stable_of_mem_choiceB hA b (hsub b) Set.subset_union_left hx
      ((hSsub (M.seller x)).mem_of_subset hmenu (hS (M.seller x) ⟨hxZ, rfl⟩)
        (Set.mem_insert _ _))
  -- The completed choice is now feasible, so the original buyer agrees.
  have hzB : z ∈ M.choiceB (M.buyer z) (A ∪ Z) := hB (M.buyer z) ⟨hz, rfl⟩
  rw [← (hcomp (M.buyer z)).eq_of_injOn (hfeas.mono (hkeep (M.buyer z)))] at hzB
  exact Set.disjoint_left.mp hdisj hz (hkeep _ hzB)

/-- With unit-demand substitutable sellers, every stable outcome of the market
with substitutable buyer completions is stable in the original market. Transfer requires
no IRC and gives one inclusion of stable sets. -/
theorem stable_of_withBuyerCompletions
    (hunit : M.SellersUnitDemand) (hSsub : ∀ s, (M.choiceS s).Substitutable)
    {A : Set X} (hA : (M.withBuyerCompletions D hcomp hsub).Stable A) : M.Stable A := by
  exact M.stable_of_withBuyerCompletions_of_feasible D hcomp hsub hSsub
    (hA.manyToOneFeasible (M.withBuyerCompletions D hcomp hsub) hunit) hA

omit D hcomp hsub in
/-- With unit-demand sellers satisfying IRC, one substitutable IRC completion per
buyer suffices for a feasible stable outcome in the original market. The original
buyers need not satisfy IRC. -/
theorem exists_stable_of_buyerCompletions
    (hunit : M.SellersUnitDemand) (hScons : ∀ s, (M.choiceS s).Consistent)
    (hcomp : M.BuyersHaveConsistentSubstitutableCompletions) :
    ∃ A : Set X, M.Stable A ∧ M.ManyToOneFeasible A := by
  classical
  choose D hDcomp hDsub hDcons using hcomp
  let N := M.withBuyerCompletions D hDcomp hDsub
  have hSsub := hunit.substitutable M hScons
  obtain ⟨A, hA⟩ := N.exists_stable ⟨hDsub, hSsub⟩ ⟨hDcons, hScons⟩
  exact ⟨A, M.stable_of_withBuyerCompletions D hDcomp hDsub hunit hSsub hA,
    hA.manyToOneFeasible N hunit⟩

omit D hcomp hsub in
/-- With unit-demand sellers and IRC on both sides, finite-valued, unilaterally
substitutable buyer rules choosing at most one contract per seller admit a feasible
stable outcome. Agent and contract types may be infinite. -/
theorem exists_stable_of_buyersUnilaterallySubstitutable_of_finiteValued
    (hunit : M.SellersUnitDemand) (hcons : M.Consistent)
    (hfeas : M.BuyersCounterpartyFeasible)
    (hUS : M.BuyersUnilaterallySubstitutable)
    (hfinite : ∀ b, (M.choiceB b).FiniteValued) :
    ∃ A : Set X, M.Stable A ∧ M.ManyToOneFeasible A :=
  M.exists_stable_of_buyerCompletions hunit hcons.2
    (M.buyersHaveConsistentSubstitutableCompletions_of_unilaterallySubstitutable_of_finiteValued
      hUS hcons.1 hfeas hfinite)

omit D hcomp hsub in
/-- On a finite contract type, buyer choices are automatically finite-valued.
With seller unit demand, IRC on both sides, buyer counterparty feasibility and
unilateral substitutability of buyers, a feasible stable outcome exists. -/
theorem exists_stable_of_buyersUnilaterallySubstitutable [Finite X]
    (hunit : M.SellersUnitDemand) (hcons : M.Consistent)
    (hfeas : M.BuyersCounterpartyFeasible)
    (hUS : M.BuyersUnilaterallySubstitutable) :
    ∃ A : Set X, M.Stable A ∧ M.ManyToOneFeasible A :=
  M.exists_stable_of_buyersUnilaterallySubstitutable_of_finiteValued
    hunit hcons hfeas hUS (fun _ _ => Set.toFinite _)

end Market

end MathEconLib.Matching
