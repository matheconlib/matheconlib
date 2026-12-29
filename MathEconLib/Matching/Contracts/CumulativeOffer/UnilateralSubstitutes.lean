/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Matching.Contracts.CumulativeOffer.Invariants
public import MathEconLib.Matching.Contracts.WeakSubstitutes

/-!
# Cumulative-offer invariants under unilateral substitutes

A buyer may recall an earlier offer under unilateral substitutability. The relevant invariant
is that an old offer chosen after a menu grows had its seller represented in that buyer's
previous choice, as long as the updated choice is finite and counterparty-feasible and the
buyer satisfies irrelevance of rejected contracts (IRC). We use
`ChoiceFunction.UnilaterallySubstitutable.exists_chosen_counterparty_of_finite_choice`
for that step. The new batch can only contain offers from sellers who had no held contract.

`CumulativeOfferProcess.Run.heldContracts_injOn_of_unilaterallySubstitutable` requires
finite-valued buyer choices, so it applies to runs over arbitrary contract types and to
arbitrary valid batches. `indRational_of_run_of_unilaterallySubstitutable` uses the same
feasibility argument with seller locality and acceptance of strictly acceptable singletons.

The menu comparison used here extends Zhang (2016), Lemma 2, p. 233. The proof of Theorem 1
in Hatfield and Kojima (2010) establishes feasibility for sequential offers using bilateral
substitutes in their preference model.

## References

* John William Hatfield and Fuhito Kojima (2010), *Substitutes and Stability for Matching
  with Contracts*, Journal of Economic Theory 145(5), 1704–1723.
  https://doi.org/10.1016/j.jet.2010.01.007.
* Jun Zhang (2016), *On sufficient conditions for the existence of stable matchings with
  contracts*, Economics Letters 145, 230–234. https://doi.org/10.1016/j.econlet.2016.06.029.
-/

@[expose] public section

namespace MathEconLib.Matching.CumulativeOffer

open MathEconLib.Choice MathEconLib.Preferences

variable {B S X : Type*}

namespace CumulativeOfferProcess

variable (P : CumulativeOfferProcess B S X)

/-- A valid batch preserves seller feasibility under unilateral substitutes and irrelevance
of rejected contracts (IRC) for each buyer, provided each updated own-menu choice is finite
and contains at most one contract per seller. -/
theorem ValidBatch.heldContracts_injOn_of_unilaterallySubstitutable
    (hUS : ∀ b, (P.choiceB b).UnilaterallySubstitutable P.seller)
    (hIRC : ∀ b, (P.choiceB b).Consistent)
    {A Q : Set X} (hQ : P.ValidBatch A Q)
    (hA : Set.InjOn P.seller (P.heldContracts A))
    (hfin : ∀ b, (P.choiceB b {x ∈ A ∪ Q | P.buyer x = b}).Finite)
    (hfeas : ∀ b, Set.InjOn P.seller (P.choiceB b {x ∈ A ∪ Q | P.buyer x = b})) :
    Set.InjOn P.seller (P.heldContracts (A ∪ Q)) := by
  -- An old offer now held by a buyer has a previously held representative for its seller
  -- at that buyer, which need not be the same contract.
  have represented {x : X} (hx : x ∈ P.heldContracts (A ∪ Q)) (hxA : x ∈ A) :
      ∃ u ∈ P.heldContracts A, P.seller u = P.seller x ∧ P.buyer u = P.buyer x := by
    have hmenu : {z ∈ A | P.buyer z = P.buyer x} ⊆
        {z ∈ A ∪ Q | P.buyer z = P.buyer x} :=
      fun _ hz ↦ ⟨Or.inl hz.1, hz.2⟩
    obtain ⟨u, hu, hsu⟩ := (hUS (P.buyer x)).exists_chosen_counterparty_of_finite_choice
      (hIRC (P.buyer x)) (hfin (P.buyer x)) (hfeas (P.buyer x)) hmenu ⟨hxA, rfl⟩
      (P.mem_heldContracts_iff.mp hx)
    exact ⟨u, ⟨P.buyer x, hu⟩, hsu, ((P.choiceB (P.buyer x)).choose_subset _ hu).2⟩
  intro x hx y hy hxy
  rcases P.heldContracts_subset _ hx with hxA | hxQ
  · obtain ⟨u, hu, hsu, hbu⟩ := represented hx hxA
    rcases P.heldContracts_subset _ hy with hyA | hyQ
    · obtain ⟨v, hv, hsv, hbv⟩ := represented hy hyA
      have huv := hA hu hv (hsu.trans (hxy.trans hsv.symm))
      have hbuyer : P.buyer x = P.buyer y := hbu.symm.trans ((congrArg P.buyer huv).trans hbv)
      have hyC := P.mem_heldContracts_iff.mp hy
      rw [← hbuyer] at hyC
      exact hfeas (P.buyer x) (P.mem_heldContracts_iff.mp hx) hyC hxy
    · exact (((hQ.2.1 y hyQ).eligible P).1 u hu (hsu.trans hxy)).elim
  · rcases P.heldContracts_subset _ hy with hyA | hyQ
    · obtain ⟨v, hv, hsv, _⟩ := represented hy hyA
      exact (((hQ.2.1 x hxQ).eligible P).1 v hv (hsv.trans hxy.symm)).elim
    · exact hQ.2.2 hxQ hyQ hxy

/-- Unilaterally substitutable, IRC, finite-valued and counterparty-feasible buyer choices
give at most one held contract per seller after any valid run. Neither the agent nor contract
types need be finite. -/
theorem Run.heldContracts_injOn_of_unilaterallySubstitutable
    (hUS : ∀ b, (P.choiceB b).UnilaterallySubstitutable P.seller)
    (hIRC : ∀ b, (P.choiceB b).Consistent)
    (hfin : ∀ b, (P.choiceB b).FiniteValued)
    (hfeas : ∀ b Y, Set.InjOn P.seller (P.choiceB b Y))
    {h : List (Set X)} (hr : P.Run h) :
    Set.InjOn P.seller (P.heldContracts (offers h)) := by
  induction hr with
  | nil =>
    intro x hx
    exact (P.heldContracts_subset ∅ hx).elim
  | cons _ hQ ih =>
    exact hQ.heldContracts_injOn_of_unilaterallySubstitutable P hUS hIRC ih
      (fun b ↦ hfin b _) (fun b ↦ hfeas b _)

end CumulativeOfferProcess

/-- Feasibility of every valid run under unilateral buyer substitutes, IRC, finite-valued
buyer choices and buyer counterparty feasibility. -/
theorem manyToOneFeasible_of_run_of_unilaterallySubstitutable (M : Market B S X)
    (pref : ∀ s, CompletePreference (Option {x : X // M.seller x = s}))
    (hUS : M.BuyersUnilaterallySubstitutable)
    (hIRC : ∀ b, (M.choiceB b).Consistent)
    (hfin : ∀ b, (M.choiceB b).FiniteValued)
    (hfeas : M.BuyersCounterpartyFeasible)
    {h : List (Set X)} (hr : (ofMarket M pref).Run h) :
    M.ManyToOneFeasible ((ofMarket M pref).heldContracts (CumulativeOfferProcess.offers h)) :=
  hr.heldContracts_injOn_of_unilaterallySubstitutable (ofMarket M pref) hUS hIRC hfin hfeas

/-- Under the unilateral-substitutes feasibility hypotheses, the held allocation is
individually rational if sellers choose locally and accept strictly acceptable singletons.
Buyer IRC supplies both idempotence and locality. -/
theorem indRational_of_run_of_unilaterallySubstitutable (M : Market B S X)
    (pref : ∀ s, CompletePreference (Option {x : X // M.seller x = s}))
    (hUS : M.BuyersUnilaterallySubstitutable)
    (hIRC : ∀ b, (M.choiceB b).Consistent)
    (hfin : ∀ b, (M.choiceB b).FiniteValued)
    (hfeas : M.BuyersCounterpartyFeasible)
    (hlocal : ∀ s A, M.choiceS s (M.sellerSide s A) = M.choiceS s A)
    (haccept : ∀ x, (ofMarket M pref).StrictlyAcceptable x → x ∈ M.choiceS (M.seller x) {x})
    {h : List (Set X)} (hr : (ofMarket M pref).Run h) :
    M.IndRational ((ofMarket M pref).heldContracts (CumulativeOfferProcess.offers h)) := by
  let P := ofMarket M pref
  let Z := P.heldContracts (CumulativeOfferProcess.offers h)
  have hZ : M.ManyToOneFeasible Z :=
    manyToOneFeasible_of_run_of_unilaterallySubstitutable M pref hUS hIRC hfin hfeas hr
  apply hZ.indRational M
  · intro b
    rw [← M.choiceB_buyerSide (hIRC b) Z]
    exact P.choice_heldContracts_eq_of_consistent hIRC _ b
  · exact fun s ↦ hlocal s Z
  · exact fun x hx ↦ haccept x (hr.strictlyAcceptable_heldContracts P x hx)

/-- In a finite contract type, a valid policy yields a seller-feasible outcome under unilateral
buyer substitutes, IRC, and buyer counterparty feasibility. The finite contract type supplies
finite-valued buyer choice. -/
theorem manyToOneFeasible_rawOutcome_of_unilaterallySubstitutable (M : Market B S X)
    [Finite X] (pref : ∀ s, CompletePreference (Option {x : X // M.seller x = s}))
    (hUS : M.BuyersUnilaterallySubstitutable)
    (hIRC : ∀ b, (M.choiceB b).Consistent)
    (hfeas : M.BuyersCounterpartyFeasible)
    {π : CumulativeOfferProcess.Policy X} (hp : (ofMarket M pref).ValidPolicy π) :
    M.ManyToOneFeasible ((ofMarket M pref).rawOutcome π) :=
  manyToOneFeasible_of_run_of_unilaterallySubstitutable M pref hUS hIRC
    (fun _ _ ↦ Set.toFinite _) hfeas ((ofMarket M pref).execute_run hp _)

/-- The outcome of a valid policy on a finite contract type is individually rational under
unilateral buyer substitutes, IRC, and buyer counterparty feasibility, if sellers choose
locally and accept strictly acceptable singletons. -/
theorem indRational_rawOutcome_of_unilaterallySubstitutable (M : Market B S X)
    [Finite X] (pref : ∀ s, CompletePreference (Option {x : X // M.seller x = s}))
    (hUS : M.BuyersUnilaterallySubstitutable)
    (hIRC : ∀ b, (M.choiceB b).Consistent)
    (hfeas : M.BuyersCounterpartyFeasible)
    (hlocal : ∀ s A, M.choiceS s (M.sellerSide s A) = M.choiceS s A)
    (haccept : ∀ x, (ofMarket M pref).StrictlyAcceptable x → x ∈ M.choiceS (M.seller x) {x})
    {π : CumulativeOfferProcess.Policy X} (hp : (ofMarket M pref).ValidPolicy π) :
    M.IndRational ((ofMarket M pref).rawOutcome π) :=
  indRational_of_run_of_unilaterallySubstitutable M pref hUS hIRC
    (fun _ _ ↦ Set.toFinite _) hfeas hlocal haccept ((ofMarket M pref).execute_run hp _)

end MathEconLib.Matching.CumulativeOffer
