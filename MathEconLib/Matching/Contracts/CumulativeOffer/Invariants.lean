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

At the end of each round, a buyer chooses from all offers it has received, including those it
rejected earlier. A seller may make a new offer only when no buyer holds one of its contracts.
A buyer that recalls a rejected offer could therefore leave a seller with two held contracts.

## Main results

* `Run.heldContracts_injOn` proves that at most one contract is held per seller. Under buyer
  substitutability, rejections persist as offers accumulate (`rejected_mono`). Each new batch
  contains at most one offer per seller, and only sellers with no held contract may propose.
  The result follows by induction, even if a buyer would choose several contracts with the
  same seller from some other menu.
* `Run.strictlyAcceptable_offers` shows that each seller strictly prefers every contract they
  propose to their outside option. This follows from admissibility alone and carries over to
  held contracts for arbitrary buyer choices.
* `indRational_of_run_of_local` proves that every agent chooses their assigned contracts from
  the full allocation. Substitutability makes each buyer's choice idempotent, so the buyer
  chooses all of its held contracts when offered just those contracts. Locality extends this
  conclusion to the full allocation. On the seller side, feasibility reduces the choice to
  an empty menu or a singleton once we use seller locality. The proposal preferences passed to
  `ofMarket` are separate from the market's seller choices. We therefore require each seller
  to accept a singleton offer whenever they strictly prefer it to being unmatched.

Buyer irrelevance of rejected contracts (IRC) implies buyer locality by market support.
When each seller uses one strict ranking for both proposals and choices,
`Market.ofSellerPreferences` supplies both seller conditions.

These results apply after any finite number of valid batches, including at termination.
The agent and contract types may be infinite. For a finite contract type, the results apply
to `rawOutcome` under any valid history-dependent policy.

## Scope and reference

Hatfield and Kojima establish feasibility in the proof of Theorem 1 for sequential offers
under bilateral substitutes in their preference model. Here sellers may have ties and may
propose in batches. We assume full buyer substitutability on arbitrary nested menus to prove
feasibility. Stability and independence of the proposal schedule are separate questions.

John William Hatfield and Fuhito Kojima (2010), *Substitutes and Stability for Matching with
Contracts*, Journal of Economic Theory 145(5), 1704–1723, §3, pp. 1710–1711.
https://doi.org/10.1016/j.jet.2010.01.007.
-/

@[expose] public section

namespace MathEconLib.Matching.CumulativeOffer

open MathEconLib.Choice MathEconLib.Preferences

variable {B S X : Type*}

namespace CumulativeOfferProcess

variable (P : CumulativeOfferProcess B S X)

/-- The seller strictly prefers contract `x` to the outside option. A tie with the outside
option excludes `x`, even when it is among the seller's best remaining contracts. -/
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

/-- If `A ⊆ D` and buyers are substitutable, any contract in `A` that is held from `D`
is already held from `A`. The offer sets need not arise along a run. -/
theorem held_of_held_of_subset (hsub : ∀ b, (P.choiceB b).Substitutable)
    {A D : Set X} (hAD : A ⊆ D) {x : X}
    (hx : x ∈ P.heldContracts D) (hxA : x ∈ A) : x ∈ P.heldContracts A := by
  apply (P.mem_heldContracts_iff).2
  have hmenus : {y ∈ A | P.buyer y = P.buyer x} ⊆
      {y ∈ D | P.buyer y = P.buyer x} := fun _ hy ↦ ⟨hAD hy.1, hy.2⟩
  exact (hsub (P.buyer x)).mem_of_subset hmenus ((P.mem_heldContracts_iff).1 hx) ⟨hxA, rfl⟩

/-- Under buyer substitutability, every rejected offer stays rejected as offers accumulate.
This holds for arbitrary nested offer sets, without IRC or finiteness. -/
theorem rejected_mono (hsub : ∀ b, (P.choiceB b).Substitutable) :
    Monotone (fun A ↦ A \ P.heldContracts A) := by
  intro A D hAD x hx
  exact ⟨hAD hx.1, fun hheld ↦ hx.2 (P.held_of_held_of_subset hsub hAD hheld hx.1)⟩

/-- Under buyer substitutability, a contract held after adding `Q` was already held or
belongs to `Q`. The set `Q` may overlap `A` and need not be a valid batch. -/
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

/-- Under buyer substitutability, a valid run leaves at most one held contract per seller.
A buyer may choose several contracts with the same seller from a menu the run never reaches. -/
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

/-- Sellers strictly prefer their held contracts to the outside option along every valid run,
regardless of how buyers choose. -/
theorem Run.strictlyAcceptable_heldContracts {h : List (Set X)} (hr : P.Run h) :
    ∀ x ∈ P.heldContracts (offers h), P.StrictlyAcceptable x :=
  fun x hx ↦ hr.strictlyAcceptable_offers P x (P.heldContracts_subset _ hx)

/-- The contracts held by buyer `b` are exactly those it chooses from its own offers in `A`. -/
theorem buyer_heldContracts_eq (A : Set X) (b : B) :
    {x ∈ P.heldContracts A | P.buyer x = b} = P.choiceB b {x ∈ A | P.buyer x = b} := by
  ext x
  constructor
  · rintro ⟨hx, hb⟩
    simpa only [hb] using (P.mem_heldContracts_iff).1 hx
  · intro hx
    exact ⟨⟨b, hx⟩, ((P.choiceB b).choose_subset _ hx).2⟩

/-- If buyer `b` has idempotent choice, it accepts all its held contracts when offered just
those contracts. The menu here contains no contracts held by other buyers. -/
theorem choice_heldContracts_eq (A : Set X) (b : B)
    (hidem : ∀ Y, P.choiceB b (P.choiceB b Y) = P.choiceB b Y) :
    P.choiceB b {x ∈ P.heldContracts A | P.buyer x = b} =
      {x ∈ P.heldContracts A | P.buyer x = b} := by
  rw [P.buyer_heldContracts_eq]
  exact hidem _

/-- Buyer IRC implies that each buyer accepts its own held contracts when offered just those
contracts, even without substitutability or a valid run. -/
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

/-- Under buyer substitutability, the contracts held along any valid run of `ofMarket` form a
many-to-one feasible allocation. This conclusion is independent of the market's seller choices. -/
theorem manyToOneFeasible_of_run (M : Market B S X)
    (pref : ∀ s, CompletePreference (Option {x : X // M.seller x = s}))
    (hsub : ∀ b, (M.choiceB b).Substitutable)
    {h : List (Set X)} (hr : (ofMarket M pref).Run h) :
    M.ManyToOneFeasible ((ofMarket M pref).heldContracts (CumulativeOfferProcess.offers h)) :=
  hr.heldContracts_injOn (ofMarket M pref) hsub

variable (M : Market B S X)
    (pref : ∀ s, CompletePreference (Option {x : X // M.seller x = s}))

/-- In a local market with substitutable buyer choices, the contracts held after any valid run
are individually rational if sellers accept every strictly acceptable contract when offered
alone. Strict acceptability is measured by the proposal preferences `pref`. -/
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

/-- For a valid run, buyer IRC supplies the buyer locality used in `indRational_of_run_of_local`.
We still assume buyer substitutability, seller locality, and seller acceptance of strictly
acceptable singletons. -/
theorem indRational_of_run
    (hsub : ∀ b, (M.choiceB b).Substitutable)
    (hcons : ∀ b, (M.choiceB b).Consistent)
    (hlocal : ∀ s A, M.choiceS s (M.sellerSide s A) = M.choiceS s A)
    (haccept : ∀ x, (ofMarket M pref).StrictlyAcceptable x → x ∈ M.choiceS (M.seller x) {x})
    {h : List (Set X)} (hr : (ofMarket M pref).Run h) :
    M.IndRational ((ofMarket M pref).heldContracts (CumulativeOfferProcess.offers h)) :=
  indRational_of_run_of_local M pref hsub
    ⟨fun b ↦ M.choiceB_buyerSide (hcons b), hlocal⟩ haccept hr

/-- On a finite contract type, any valid policy yields an individually rational outcome under
buyer substitutability, locality on both sides, and seller acceptance of strictly acceptable
singletons. The policy may depend on the full history. -/
theorem indRational_rawOutcome_of_local [Finite X]
    (hsub : ∀ b, (M.choiceB b).Substitutable) (hlocal : M.Local)
    (haccept : ∀ x, (ofMarket M pref).StrictlyAcceptable x → x ∈ M.choiceS (M.seller x) {x})
    {π : CumulativeOfferProcess.Policy X} (hp : (ofMarket M pref).ValidPolicy π) :
    M.IndRational ((ofMarket M pref).rawOutcome π) :=
  indRational_of_run_of_local M pref hsub hlocal haccept ((ofMarket M pref).execute_run hp _)

/-- On a finite contract type, any valid policy yields an individually rational outcome if
buyers satisfy substitutability and IRC, and sellers choose locally and accept each strictly
acceptable contract when offered alone. -/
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

/-- If each seller uses one strict ranking for proposals and choices, buyer substitutability
and buyer locality suffice for individual rationality after every valid run. -/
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

/-- If each seller uses one strict ranking for proposals and choices, buyer substitutability
and buyer IRC suffice for individual rationality after every valid run. -/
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
