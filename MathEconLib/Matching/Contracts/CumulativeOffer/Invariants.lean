/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import MathEconLib.Matching.Contracts.CumulativeOffer.Termination
public import MathEconLib.Matching.Contracts.ManyToOne

/-!
# Feasibility and individual rationality of cumulative offers

These invariants hold for partial as well as terminal valid runs.

## Main definitions

`StrictlyAcceptable` means strictly preferred to the proposer's outside option.

## Main statements

* Rejection persistence (`held_of_held_of_subset`, `rejected_mono`, and
  `heldContracts_union_subset`) assumes buyer substitutability, for arbitrary offer sets.
* One-step proposer feasibility assumes buyer substitutability, a valid batch, and proposer
  feasibility before the batch. Run feasibility assumes buyer substitutability and a valid run.
* Proposer acceptability assumes a valid run, without buyer substitutability or IRC.
* Choosing held contracts from themselves uses buyer idempotence on arbitrary offer sets.
  Either substitutability or IRC supplies idempotence.
* Market individual rationality uses buyer substitutability and locality on both sides, plus
  seller acceptance of strictly acceptable singleton menus. Buyer IRC supplies buyer locality.
  Strict preference-induced seller choices supply both seller conditions.
* Policy-outcome corollaries assume a finite contract type and a valid policy, together with
  the choice hypotheses of the corresponding run result.

Substitutability prevents recall of previously rejected contracts. Together with proposal
eligibility and the batch restriction, this preserves at most one held contract per proposer.
Seller-choice compatibility is explicit because `ofMarket` uses only the market's buyer choices.

-/

@[expose] public section

namespace MathEconLib.Matching.CumulativeOffer

open MathEconLib.Choice MathEconLib.Preferences

variable {B S X : Type*}

namespace CumulativeOfferProcess

variable (P : CumulativeOfferProcess B S X)

/-- Strict acceptability relative to the proposer's outside option. -/
def StrictlyAcceptable (x : X) : Prop :=
  (P.pref (P.seller x)).lt none (some ⟨x, rfl⟩)

/-- A contract is held precisely when its own buyer chooses it from that buyer's offer menu. -/
theorem mem_heldContracts_iff {A : Set X} {x : X} :
    x ∈ P.heldContracts A ↔ x ∈ P.choiceB (P.buyer x) {y ∈ A | P.buyer y = P.buyer x} := by
  constructor
  · rintro ⟨b, hx⟩
    have hb := ((P.choiceB b).choose_subset _ hx).2
    simpa only [hb] using hx
  · intro hx
    exact ⟨P.buyer x, hx⟩

/-- An admissible proposal is strictly acceptable. -/
theorem Admissible.strictlyAcceptable {A : Set X} {x : X} (h : P.Admissible A x) :
    P.StrictlyAcceptable x := by
  rcases h with ⟨s, ⟨x, hs⟩, rfl, _, hx⟩
  subst s
  exact hx.1.2

/-- Under buyer substitutability, a previously offered contract held after offer-set expansion
was already held before it. Requires nested offer sets and membership in the smaller set;
no valid-run, IRC, or finiteness hypothesis is used. -/
theorem held_of_held_of_subset (hsub : ∀ b, (P.choiceB b).Substitutable)
    {A D : Set X} (hAD : A ⊆ D) {x : X}
    (hx : x ∈ P.heldContracts D) (hxA : x ∈ A) : x ∈ P.heldContracts A := by
  apply (P.mem_heldContracts_iff).2
  have hmenus : {y ∈ A | P.buyer y = P.buyer x} ⊆
      {y ∈ D | P.buyer y = P.buyer x} := fun _ hy ↦ ⟨hAD hy.1, hy.2⟩
  exact (hsub (P.buyer x)).mem_of_subset hmenus ((P.mem_heldContracts_iff).1 hx) ⟨hxA, rfl⟩

/-- Under buyer substitutability, rejections persist under expansion of accumulated offers.
No valid-run, IRC, or finiteness hypothesis is used. -/
theorem rejected_mono (hsub : ∀ b, (P.choiceB b).Substitutable) :
    Monotone (fun A ↦ A \ P.heldContracts A) := by
  intro A D hAD x hx
  exact ⟨hAD hx.1, fun hheld ↦ hx.2 (P.held_of_held_of_subset hsub hAD hheld hx.1)⟩

/-- Under buyer substitutability, every contract held from enlarged offers was previously held
or belongs to the newly added set. The added set need not be a valid batch. -/
theorem heldContracts_union_subset (hsub : ∀ b, (P.choiceB b).Substitutable) (A Q : Set X) :
    P.heldContracts (A ∪ Q) ⊆ P.heldContracts A ∪ Q := by
  intro x hx
  rcases P.heldContracts_subset (A ∪ Q) hx with hxA | hxQ
  · exact Or.inl (P.held_of_held_of_subset hsub Set.subset_union_left hx hxA)
  · exact Or.inr hxQ

/-- Buyer substitutability and a valid batch preserve at most one held contract per proposer,
assuming this property before the batch. No IRC or finiteness hypothesis is used. -/
theorem ValidBatch.heldContracts_injOn (hsub : ∀ b, (P.choiceB b).Substitutable)
    {A Q : Set X} (hQ : P.ValidBatch A Q) (hA : Set.InjOn P.seller (P.heldContracts A)) :
    Set.InjOn P.seller (P.heldContracts (A ∪ Q)) := by
  intro x hx y hy hxy
  rcases P.heldContracts_union_subset hsub A Q hx with hx | hx
  · rcases P.heldContracts_union_subset hsub A Q hy with hy | hy
    · exact hA hx hy hxy
    · exact ((hQ.2.1 y hy).eligible P).1 x hx hxy |>.elim
  · rcases P.heldContracts_union_subset hsub A Q hy with hy | hy
    · exact ((hQ.2.1 x hx).eligible P).1 y hy hxy.symm |>.elim
    · exact hQ.2.2 hx hy hxy

/-- Every valid run has at most one held contract per proposer under buyer substitutability.
Buyer choices may select multiple contracts with a proposer off the run. -/
theorem Run.heldContracts_injOn (hsub : ∀ b, (P.choiceB b).Substitutable)
    {h : List (Set X)} (hr : P.Run h) : Set.InjOn P.seller (P.heldContracts (offers h)) := by
  induction hr with
  | nil =>
    intro x hx
    exact (P.heldContracts_subset ∅ hx).elim
  | cons _ hQ ih => exact hQ.heldContracts_injOn P hsub ih

/-- Every contract offered during a valid run is strictly acceptable to its proposer.
No buyer substitutability, IRC, or finiteness hypothesis is used. -/
theorem Run.strictlyAcceptable_offers {h : List (Set X)} (hr : P.Run h) :
    ∀ x ∈ offers h, P.StrictlyAcceptable x := by
  induction hr with
  | nil => exact fun _ hx ↦ hx.elim
  | cons _ hQ ih =>
    intro x hx
    rcases hx with hx | hx
    · exact ih x hx
    · exact (hQ.2.1 x hx).strictlyAcceptable P

/-- Held contracts inherit proposer acceptability, with no buyer regularity assumptions. -/
theorem Run.strictlyAcceptable_heldContracts {h : List (Set X)} (hr : P.Run h) :
    ∀ x ∈ P.heldContracts (offers h), P.StrictlyAcceptable x :=
  fun x hx ↦ hr.strictlyAcceptable_offers P x (P.heldContracts_subset _ hx)

/-- A buyer's part of aggregate held contracts is exactly that buyer's choice
from its own offers. -/
theorem buyer_heldContracts_eq (A : Set X) (b : B) :
    {x ∈ P.heldContracts A | P.buyer x = b} = P.choiceB b {x ∈ A | P.buyer x = b} := by
  ext x
  constructor
  · rintro ⟨hx, hb⟩
    simpa only [hb] using (P.mem_heldContracts_iff).1 hx
  · intro hx
    exact ⟨⟨b, hx⟩, ((P.choiceB b).choose_subset _ hx).2⟩

/-- An idempotent buyer chooses its held contracts from themselves on every offer set. -/
theorem choice_heldContracts_eq (A : Set X) (b : B)
    (hidem : ∀ Y, P.choiceB b (P.choiceB b Y) = P.choiceB b Y) :
    P.choiceB b {x ∈ P.heldContracts A | P.buyer x = b} =
      {x ∈ P.heldContracts A | P.buyer x = b} := by
  rw [P.buyer_heldContracts_eq]
  exact hidem _

/-- Buyer IRC suffices for choosing held contracts from themselves, even without
substitutability or a run hypothesis. -/
theorem choice_heldContracts_eq_of_consistent (hcons : ∀ b, (P.choiceB b).Consistent)
    (A : Set X) (b : B) :
    P.choiceB b {x ∈ P.heldContracts A | P.buyer x = b} =
      {x ∈ P.heldContracts A | P.buyer x = b} :=
  P.choice_heldContracts_eq A b (hcons b).idempotent

/-- On a finite contract type, a valid policy produces at most one held contract per proposer
under buyer substitutability. No buyer IRC hypothesis is used. -/
theorem rawOutcome_injOn [Finite X] (hsub : ∀ b, (P.choiceB b).Substitutable)
    {π : Policy X} (hp : P.ValidPolicy π) : Set.InjOn P.seller (P.rawOutcome π) :=
  (P.execute_run hp _).heldContracts_injOn P hsub

end CumulativeOfferProcess

/-- Under buyer substitutability, valid market-adapted runs satisfy the library's many-to-one
feasibility predicate. No buyer IRC, seller-choice compatibility, or finiteness is assumed. -/
theorem manyToOneFeasible_of_run (M : Market B S X)
    (pref : ∀ s, CompletePreference (Option {x : X // M.seller x = s}))
    (hsub : ∀ b, (M.choiceB b).Substitutable)
    {h : List (Set X)} (hr : (ofMarket M pref).Run h) :
    M.ManyToOneFeasible ((ofMarket M pref).heldContracts (CumulativeOfferProcess.offers h)) :=
  hr.heldContracts_injOn (ofMarket M pref) hsub

variable (M : Market B S X)
    (pref : ∀ s, CompletePreference (Option {x : X // M.seller x = s}))

/-- A valid run yields an individually rational allocation under buyer substitutability,
buyer and seller locality, and seller acceptance of strictly acceptable singletons. -/
theorem indRational_of_run_of_local
    (hsub : ∀ b, (M.choiceB b).Substitutable) (hlocal : M.Local)
    (haccept : ∀ x, (ofMarket M pref).StrictlyAcceptable x → x ∈ M.choiceS (M.seller x) {x})
    {h : List (Set X)} (hr : (ofMarket M pref).Run h) :
    M.IndRational ((ofMarket M pref).heldContracts (CumulativeOfferProcess.offers h)) := by
  let P := ofMarket M pref
  let Z := P.heldContracts (CumulativeOfferProcess.offers h)
  apply (manyToOneFeasible_of_run M pref hsub hr).indRational M
  · intro b
    rw [← hlocal.1 b Z]
    exact P.choice_heldContracts_eq _ b (hsub b).idempotent
  · exact fun s ↦ hlocal.2 s Z
  · exact fun x hx ↦ haccept x (hr.strictlyAcceptable_heldContracts P x hx)

/-- Buyer IRC supplies buyer locality for individual rationality along valid runs. -/
theorem indRational_of_run
    (hsub : ∀ b, (M.choiceB b).Substitutable)
    (hcons : ∀ b, (M.choiceB b).Consistent)
    (hlocal : ∀ s A, M.choiceS s (M.sellerSide s A) = M.choiceS s A)
    (haccept : ∀ x, (ofMarket M pref).StrictlyAcceptable x → x ∈ M.choiceS (M.seller x) {x})
    {h : List (Set X)} (hr : (ofMarket M pref).Run h) :
    M.IndRational ((ofMarket M pref).heldContracts (CumulativeOfferProcess.offers h)) :=
  indRational_of_run_of_local M pref hsub
    ⟨fun b ↦ M.choiceB_buyerSide (hcons b), hlocal⟩ haccept hr

/-- Finite execution inherits individual rationality under locality for a valid policy. -/
theorem indRational_rawOutcome_of_local [Finite X]
    (hsub : ∀ b, (M.choiceB b).Substitutable) (hlocal : M.Local)
    (haccept : ∀ x, (ofMarket M pref).StrictlyAcceptable x → x ∈ M.choiceS (M.seller x) {x})
    {π : CumulativeOfferProcess.Policy X} (hp : (ofMarket M pref).ValidPolicy π) :
    M.IndRational ((ofMarket M pref).rawOutcome π) :=
  indRational_of_run_of_local M pref hsub hlocal haccept ((ofMarket M pref).execute_run hp _)

/-- Buyer IRC also gives individual rationality for finite execution of a valid policy. -/
theorem indRational_rawOutcome [Finite X]
    (hsub : ∀ b, (M.choiceB b).Substitutable)
    (hcons : ∀ b, (M.choiceB b).Consistent)
    (hlocal : ∀ s A, M.choiceS s (M.sellerSide s A) = M.choiceS s A)
    (haccept : ∀ x, (ofMarket M pref).StrictlyAcceptable x → x ∈ M.choiceS (M.seller x) {x})
    {π : CumulativeOfferProcess.Policy X} (hp : (ofMarket M pref).ValidPolicy π) :
    M.IndRational ((ofMarket M pref).rawOutcome π) :=
  indRational_of_run M pref hsub hcons hlocal haccept ((ofMarket M pref).execute_run hp _)

section SellerPreferences

variable (buyer : X → B) (seller : X → S) (choiceB : B → ChoiceFunction X)
    (hB : ∀ ⦃b Y x⦄, x ∈ choiceB b Y → buyer x = b)
    (pref : ∀ s, LinearOrder (Option {x : X // seller x = s}))

/-- With strict preference-induced sellers, buyer substitutability and buyer locality suffice
for individual rationality in every valid run. -/
theorem indRational_ofSellerPreferences_of_run_of_local
    (hsub : ∀ b, (choiceB b).Substitutable)
    (hlocal : ∀ b A, choiceB b {x ∈ A | buyer x = b} = choiceB b A)
    {h : List (Set X)}
    (hr : (ofMarket (Market.ofSellerPreferences buyer seller choiceB hB pref)
      (fun s ↦ CompletePreference.ofLinearOrder (pref s))).Run h) :
    (Market.ofSellerPreferences buyer seller choiceB hB pref).IndRational
      ((ofMarket (Market.ofSellerPreferences buyer seller choiceB hB pref)
        (fun s ↦ CompletePreference.ofLinearOrder (pref s))).heldContracts
          (CumulativeOfferProcess.offers h)) := by
  apply indRational_of_run_of_local _ _ hsub
    ⟨hlocal, Market.choiceS_sellerSide_ofSellerPreferences buyer seller choiceB hB pref⟩ ?_ hr
  intro x hx
  let := pref (seller x)
  exact Market.mem_choiceS_singleton_ofSellerPreferences buyer seller choiceB hB pref x
    (lt_iff_le_not_ge.mpr hx)

/-- For preference-induced sellers, buyer IRC supplies the buyer-locality hypothesis. -/
theorem indRational_ofSellerPreferences_of_run
    (hsub : ∀ b, (choiceB b).Substitutable)
    (hcons : ∀ b, (choiceB b).Consistent)
    {h : List (Set X)}
    (hr : (ofMarket (Market.ofSellerPreferences buyer seller choiceB hB pref)
      (fun s ↦ CompletePreference.ofLinearOrder (pref s))).Run h) :
    (Market.ofSellerPreferences buyer seller choiceB hB pref).IndRational
      ((ofMarket (Market.ofSellerPreferences buyer seller choiceB hB pref)
        (fun s ↦ CompletePreference.ofLinearOrder (pref s))).heldContracts
          (CumulativeOfferProcess.offers h)) :=
  indRational_ofSellerPreferences_of_run_of_local buyer seller choiceB hB pref hsub
    (fun b ↦ (Market.ofSellerPreferences buyer seller choiceB hB pref).choiceB_buyerSide
      (hcons b)) hr

end SellerPreferences

end MathEconLib.Matching.CumulativeOffer
