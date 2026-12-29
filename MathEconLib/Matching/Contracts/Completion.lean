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
with the same seller. Substitutability ensures that each completed buyer chooses
only its own contracts. The contract endpoints and seller choices stay fixed.

Stability transfers from the completed market to the original market when sellers
are substitutable and the outcome has at most one contract per buyer–seller pair.
A seller may contract with several buyers. At this outcome, each completed buyer's
choice is feasible for that buyer, so individual rationality is unchanged.

If a set of new contracts blocked in the original market, any new contract chosen by
a completed buyer on the enlarged menu would block by itself in the completed market.
Thus each completed buyer takes only its own incumbent contracts. Its choice still
has at most one contract per seller and must agree with the original buyer's choice,
contradicting the block.

Transfer runs from completed to original stability. It needs no irrelevance of
rejected contracts (IRC). Going the other way requires more care. A buyer could
accept a new offer alongside an incumbent contract with the same seller, creating
a block against a previously stable outcome. The one-hospital case is studied in
`RosterUniformPreservation`.

For existence, assume substitutable IRC sellers choosing at most one contract
per buyer and substitutable IRC buyer completions. Under seller unit demand,
seller IRC implies substitutability and the stable outcome assigns at most one
contract to each seller overall.

These results allow arbitrary agent and contract types. The unilateral-substitutability
corollaries use finite-valued buyer choices and include the finite-contract case.
No law of aggregate demand is required.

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

/-- Each buyer and seller sign at most one contract with each other. Either side
may contract with several distinct partners. -/
def OneContractPerPair (A : Set X) : Prop :=
  ∀ b, Set.InjOn M.seller (M.buyerSide b A)

/-- In a many-to-one feasible outcome no seller signs twice, even across buyers. -/
theorem ManyToOneFeasible.oneContractPerPair {A : Set X} (hA : M.ManyToOneFeasible A) :
    M.OneContractPerPair A :=
  fun b ↦ Set.InjOn.mono (M.buyerSide_subset b A) hA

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

/-- If no pair signs twice, each completed buyer chooses at most one contract per
seller. Agreement on these choices and unchanged seller choices give the same
individual rationality test, even with sellers who serve several buyers. -/
theorem indRational_withBuyerCompletions_iff_of_oneContractPerPair {A : Set X}
    (hA : M.OneContractPerPair A) :
    (M.withBuyerCompletions D hcomp hsub).IndRational A ↔ M.IndRational A := by
  have heq : ∀ b, D b A = M.choiceB b A :=
    fun b ↦ (hcomp b).eq_of_injOn ((hA b).mono
      ((M.withBuyerCompletions D hcomp hsub).choiceB_subset_buyerSide b A))
  change ((∀ b, D b A = M.buyerSide b A) ∧
    ∀ s, M.choiceS s A = M.sellerSide s A) ↔ _
  simp only [heq, IndRational]

/-- Individual rationality agrees on every many-to-one feasible outcome. -/
theorem indRational_withBuyerCompletions_iff {A : Set X}
    (hA : M.ManyToOneFeasible A) :
    (M.withBuyerCompletions D hcomp hsub).IndRational A ↔ M.IndRational A :=
  M.indRational_withBuyerCompletions_iff_of_oneContractPerPair D hcomp hsub
    (hA.oneContractPerPair M)

/-- With substitutable sellers, a stable outcome under substitutable buyer completions
transfers if each buyer–seller pair signs at most once in this outcome. Neither side
needs to satisfy IRC or unit demand. -/
theorem stable_of_withBuyerCompletions_of_oneContractPerPair
    (hSsub : ∀ s, (M.choiceS s).Substitutable) {A : Set X} (hfeas : M.OneContractPerPair A)
    (hA : (M.withBuyerCompletions D hcomp hsub).Stable A) : M.Stable A := by
  let N := M.withBuyerCompletions D hcomp hsub
  refine ⟨(M.indRational_withBuyerCompletions_iff_of_oneContractPerPair
    D hcomp hsub hfeas).mp hA.1, ?_⟩
  rintro Z ⟨⟨z, hz⟩, hdisj, hB, hS⟩
  -- A new contract chosen by a completed buyer would block by itself.
  have hkeep (b : B) : D b (A ∪ Z) ⊆ M.buyerSide b A := by
    intro x hx
    refine ⟨?_, N.buyer_eq_of_mem (b := b) (Y := A ∪ Z) hx⟩
    rcases (D b).choose_subset _ hx with hxA | hxZ
    · exact hxA
    have hmenu : insert x A ⊆ A ∪ Z :=
      Set.insert_subset_iff.mpr ⟨Or.inr hxZ, Set.subset_union_left⟩
    exact N.mem_of_stable_of_mem_choiceB hA b (hsub b) Set.subset_union_left hx
      ((hSsub (M.seller x)).mem_of_subset hmenu (hS (M.seller x) ⟨hxZ, rfl⟩)
        (Set.mem_insert _ _))
  -- The completed choice is now feasible, so the original buyer agrees.
  have hzB : z ∈ M.choiceB (M.buyer z) (A ∪ Z) := hB (M.buyer z) ⟨hz, rfl⟩
  rw [← (hcomp (M.buyer z)).eq_of_injOn ((hfeas _).mono (hkeep (M.buyer z)))] at hzB
  exact Set.disjoint_left.mp hdisj hz (hkeep _ hzB).1

/-- A many-to-one feasible stable outcome transfers under seller substitutability.
Feasibility of the particular outcome suffices. -/
theorem stable_of_withBuyerCompletions_of_feasible
    (hSsub : ∀ s, (M.choiceS s).Substitutable) {A : Set X} (hfeas : M.ManyToOneFeasible A)
    (hA : (M.withBuyerCompletions D hcomp hsub).Stable A) : M.Stable A :=
  M.stable_of_withBuyerCompletions_of_oneContractPerPair D hcomp hsub hSsub
    (hfeas.oneContractPerPair M) hA

/-- With unit-demand substitutable sellers, every stable outcome of the market
with substitutable buyer completions is stable in the original market. Transfer requires
no IRC and gives one inclusion of stable sets. -/
theorem stable_of_withBuyerCompletions
    (hunit : M.SellersUnitDemand) (hSsub : ∀ s, (M.choiceS s).Substitutable)
    {A : Set X} (hA : (M.withBuyerCompletions D hcomp hsub).Stable A) : M.Stable A := by
  exact M.stable_of_withBuyerCompletions_of_feasible D hcomp hsub hSsub
    (hA.manyToOneFeasible (M.withBuyerCompletions D hcomp hsub) hunit) hA

omit D hcomp hsub in
/-- If substitutable IRC sellers take at most one contract per buyer, one
substitutable IRC completion per buyer suffices for a stable outcome in which
no buyer–seller pair signs twice. Original buyers need not satisfy IRC. -/
theorem exists_stable_of_buyerCompletions_of_sellerFeasibility
    (hSsub : ∀ s, (M.choiceS s).Substitutable) (hScons : ∀ s, (M.choiceS s).Consistent)
    (hSfeas : ∀ s Y, Set.InjOn M.buyer (M.choiceS s Y))
    (hcomp : M.BuyersHaveConsistentSubstitutableCompletions) :
    ∃ A : Set X, M.Stable A ∧ M.OneContractPerPair A := by
  classical
  choose D hDcomp hDsub hDcons using hcomp
  let N := M.withBuyerCompletions D hDcomp hDsub
  obtain ⟨A, hA⟩ := N.exists_stable ⟨hDsub, hSsub⟩ ⟨hDcons, hScons⟩
  have hf : M.OneContractPerPair A := by
    intro b x hx y hy he
    have hyS : y ∈ M.choiceS (M.seller y) A := N.mem_choiceS_of_indRational hA.1 hy.1
    rw [← he] at hyS
    exact hSfeas (M.seller x) A (N.mem_choiceS_of_indRational hA.1 hx.1) hyS
      (hx.2.trans hy.2.symm)
  exact ⟨A, M.stable_of_withBuyerCompletions_of_oneContractPerPair
    D hDcomp hDsub hSsub hf hA, hf⟩

omit D hcomp hsub in
/-- With unit-demand sellers satisfying IRC, one substitutable IRC completion per
buyer suffices for a feasible stable outcome in the original market. The original
buyers need not satisfy IRC. -/
theorem exists_stable_of_buyerCompletions
    (hunit : M.SellersUnitDemand) (hScons : ∀ s, (M.choiceS s).Consistent)
    (hcomp : M.BuyersHaveConsistentSubstitutableCompletions) :
    ∃ A : Set X, M.Stable A ∧ M.ManyToOneFeasible A := by
  obtain ⟨A, hA, -⟩ := M.exists_stable_of_buyerCompletions_of_sellerFeasibility
    (hunit.substitutable M hScons) hScons
    (fun s Y ⦃_⦄ hx ⦃_⦄ hy _ ↦ hunit s Y hx hy) hcomp
  exact ⟨A, hA, hA.manyToOneFeasible M hunit⟩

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
