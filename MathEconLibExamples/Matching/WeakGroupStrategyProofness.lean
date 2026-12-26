/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

public import MathEconLib.Matching.Contracts.GroupStrategyProofness

/-!
# Weak but not strong group strategy-proofness

Two sellers, a *helper* (`false`) and a *beneficiary* (`true`), each own one contract with a single
buyer. The helper is never matched, but her contract's position in her report controls
availability: the beneficiary's contract is available exactly when the helper reports her own
contract above the outside option. When it is available, the beneficiary receives her reported
favorite of that contract and the outside option.

Every outcome contains at most the beneficiary's contract, so the mechanism is feasible at every
strict report profile. A coalition containing the helper cannot make all members strictly better
off, since the helper is always unmatched; the beneficiary alone cannot gain, since she already
receives her favorite available option. Hence the mechanism is weakly group strategy-proof on the
full report domain. It is not strongly group strategy-proof: when the helper truthfully rejects her
contract and the beneficiary wants hers, the helper can report her contract as acceptable. She
remains unmatched, which is a weak improvement, and the beneficiary is matched.

This separates incentive properties of feasible mechanisms; the mechanism is not claimed to be
stable or efficient.

## Main definitions

* `helper`, `beneficiary`, `helperContract`, `beneficiaryContract`.
* `accepts` and `rejects`: the two strict reports of each seller.
* `mechanism`: the availability mechanism above, with a single buyer accepting every menu.
* `truthful`, `deviation`: the profiles in the strong group manipulation.

## Main statements

* `feasibleOn_univ`: the outcome is many-to-one feasible at every report profile.
* `weakGroupStrategyProofOn_univ`: no nonempty coalition can strictly benefit every member.
* `strategyProofOn_univ`: strategy-proofness, derived from the weak group property.
* `deviation_weakly_improves`, `deviation_strictly_improves_beneficiary`: the checked witness.
* `not_strongGroupStrategyProofOn_univ`: the strong group property fails.
-/

@[expose] public section

namespace MathEconLibExamples.Matching.WeakGroupStrategyProofness

open MathEconLib.Choice MathEconLib.Matching

/-- Contracts are identified with their sellers: one contract per seller. -/
abbrev Contract := Bool

/-- The single buyer. -/
def buyer (_ : Contract) : Unit := ()

/-- Each contract is sold by the seller with the same name. -/
def seller (x : Contract) : Bool := x

/-- The seller who is never matched. -/
abbrev helper : Bool := false

/-- The seller whose contract the helper's report makes available. -/
abbrev beneficiary : Bool := true

/-- Seller `s`'s own contracts and the outside option. -/
abbrev Option' (s : Bool) := Option {x : Contract // seller x = s}

/-- Seller `s`'s unique contract. -/
def ownContract (s : Bool) : {x : Contract // seller x = s} := ⟨s, rfl⟩

/-- The helper's contract. -/
abbrev helperContract : {x : Contract // seller x = helper} := ownContract helper

/-- The beneficiary's contract. -/
abbrev beneficiaryContract : {x : Contract // seller x = beneficiary} := ownContract beneficiary

/-- Each seller owns exactly one contract. -/
theorem own_eq (s : Bool) (x : {x : Contract // seller x = s}) : x = ownContract s :=
  Subtype.ext x.property

/-- Participation is an injective rank: each seller owns one contract. -/
theorem isSome_injective (s : Bool) : Function.Injective (fun o : Option' s ↦ o.isSome) := by
  intro a b h
  cases a <;> cases b <;> simp_all [own_eq s]

/-- The report ranking one's own contract above the outside option. -/
@[instance_reducible] def accepts (s : Bool) : LinearOrder (Option' s) :=
  LinearOrder.lift' (fun o ↦ o.isSome) (isSome_injective s)

/-- The report ranking the outside option above one's own contract. -/
@[instance_reducible] def rejects (s : Bool) : LinearOrder (Option' s) :=
  LinearOrder.lift' (fun o ↦ OrderDual.toDual o.isSome) (isSome_injective s)

/-- The single buyer accepts its entire menu. -/
def buyerChoice (_ : Unit) : ChoiceFunction Contract :=
  ⟨id, fun _ ↦ Set.Subset.rfl⟩

theorem buyerSupport ⦃b : Unit⦄ ⦃Y : Set Contract⦄ ⦃x : Contract⦄
    (_ : x ∈ buyerChoice b Y) : buyer x = b := Subsingleton.elim _ _

/-- The beneficiary's contract is available when the helper reports her contract acceptable. -/
def Available (P : SellerPreferenceProfile seller) : Prop :=
  (P helper).lt none (some helperContract)

/-- Under `P`, the beneficiary prefers her contract to the outside option. -/
def BeneficiaryAccepts (P : SellerPreferenceProfile seller) : Prop :=
  (P beneficiary).lt none (some beneficiaryContract)

/-- The availability mechanism. The helper is never matched; the beneficiary receives her contract
exactly when it is available and she reports it above the outside option. -/
abbrev mechanism : ProposerMechanism Unit Bool Contract where
  buyer := buyer
  seller := seller
  choiceB := buyerChoice
  buyer_eq_of_mem := buyerSupport
  outcome P := {x | x = beneficiary ∧ Available P ∧ BeneficiaryAccepts P}

/-- Every outcome contains at most the beneficiary's contract. -/
theorem outcome_subset (P : SellerPreferenceProfile seller) :
    mechanism.outcome P ⊆ {beneficiary} :=
  fun _ hx ↦ hx.1

/-- The mechanism is feasible at every strict report profile. -/
theorem feasibleOn_univ : mechanism.FeasibleOn Set.univ :=
  fun P _ ↦ (Set.subsingleton_singleton.anti (outcome_subset P)).injOn _

/-- The helper is unassigned at every profile. -/
theorem assignment_helper (P : SellerPreferenceProfile mechanism.seller) :
    mechanism.assignment P helper = none :=
  (Market.sellerAssignment_eq_none_iff _ _ _).mpr fun x hx hxs ↦ by
    have hx' : x = beneficiary := hx.1
    subst hx'
    exact Bool.noConfusion (show true = false from hxs)

open Classical in
/-- The beneficiary's assignment: her contract if it is available and she accepts it. -/
theorem assignment_beneficiary (P : SellerPreferenceProfile mechanism.seller) :
    mechanism.assignment P beneficiary =
      if Available P ∧ BeneficiaryAccepts P then some beneficiaryContract else none := by
  split_ifs with h
  · exact Market.sellerAssignment_eq_some (feasibleOn_univ P trivial) _ ⟨rfl, h⟩
  · exact (Market.sellerAssignment_eq_none_iff _ _ _).mpr fun x hx _ ↦ h hx.2

/-- The beneficiary cannot strictly gain by any change of reports, even with the helper's help,
when the helper's report is fixed. -/
theorem not_beneficiary_lt_of_helper_eq {P P' : SellerPreferenceProfile mechanism.seller}
    (hhelper : P' helper = P helper) :
    ¬ (P beneficiary).lt (mechanism.assignment P beneficiary)
      (mechanism.assignment P' beneficiary) := by
  classical
  have havail : Available P' ↔ Available P := by
    unfold Available
    rw [hhelper]
  have irr : ∀ a, ¬ (P beneficiary).lt a a := fun a ↦ @lt_irrefl _ (P beneficiary).toPreorder a
  rw [assignment_beneficiary, assignment_beneficiary, havail]
  by_cases h : Available P ∧ BeneficiaryAccepts P
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    split_ifs
    · exact irr _
    · exact @lt_asymm _ (P beneficiary).toPreorder _ _ h.2
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    split_ifs with h'
    · exact fun hlt ↦ h ⟨h'.1, hlt⟩
    · exact irr _

/-- **Weak group strategy-proofness** on all strict report profiles. -/
theorem weakGroupStrategyProofOn_univ : mechanism.WeakGroupStrategyProofOn Set.univ := by
  rintro P T P' hT ⟨_, _, hout⟩ hlt
  by_cases hhelper : helper ∈ T
  · have h := hlt helper hhelper
    rw [assignment_helper, assignment_helper] at h
    exact @lt_irrefl _ (P helper).toPreorder _ h
  · obtain ⟨s, hs⟩ := hT
    have hsb : s = beneficiary := by
      cases s
      · exact (hhelper hs).elim
      · rfl
    subst hsb
    exact not_beneficiary_lt_of_helper_eq (hout helper hhelper) (hlt _ hs)

/-- **Strategy-proofness**, applying `WeakGroupStrategyProofOn.strategyProofOn`. -/
theorem strategyProofOn_univ : mechanism.StrategyProofOn Set.univ :=
  weakGroupStrategyProofOn_univ.strategyProofOn

/-- The true profile: the helper rejects her contract and the beneficiary accepts hers. -/
@[instance_reducible] def truthful : SellerPreferenceProfile seller
  | false => rejects false
  | true => accepts true

/-- The coalitional deviation: the helper reports her contract acceptable, and the beneficiary
keeps her true report. -/
@[instance_reducible] def deviation : SellerPreferenceProfile seller := accepts

theorem not_available_truthful : ¬ Available truthful :=
  (by decide : ¬ (OrderDual.toDual false < OrderDual.toDual true))

theorem available_deviation : Available deviation := (by decide : false < true)

theorem beneficiaryAccepts_truthful : BeneficiaryAccepts truthful :=
  (by decide : false < true)

theorem beneficiaryAccepts_deviation : BeneficiaryAccepts deviation :=
  beneficiaryAccepts_truthful

/-- At the true profile nobody is matched. -/
theorem assignment_beneficiary_truthful : mechanism.assignment truthful beneficiary = none :=
  (assignment_beneficiary truthful).trans
    (ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ not_available_truthful h.1))

/-- After the deviation the beneficiary is matched. -/
theorem assignment_beneficiary_deviation :
    mechanism.assignment deviation beneficiary = some beneficiaryContract :=
  (assignment_beneficiary deviation).trans
    (ite_eq_left_of_eq_true _ _ (eq_true ⟨available_deviation, beneficiaryAccepts_deviation⟩))

/-- The deviation changes only the helper's report. -/
theorem deviation_eq_update :
    deviation = Function.update truthful helper (accepts helper) := by
  funext s
  cases s <;> rfl

/-- Both coalition members are weakly better off by their true preferences. -/
theorem deviation_weakly_improves (s : Bool) :
    (truthful s).le (mechanism.assignment truthful s) (mechanism.assignment deviation s) := by
  cases s
  · rw [assignment_helper, assignment_helper]
    exact @le_refl _ (truthful helper).toPreorder _
  · rw [assignment_beneficiary_truthful, assignment_beneficiary_deviation]
    exact @le_of_lt _ (truthful beneficiary).toPreorder _ _ beneficiaryAccepts_truthful

/-- The beneficiary is strictly better off. -/
theorem deviation_strictly_improves_beneficiary :
    (truthful beneficiary).lt (mechanism.assignment truthful beneficiary)
      (mechanism.assignment deviation beneficiary) := by
  rw [assignment_beneficiary_truthful, assignment_beneficiary_deviation]
  exact beneficiaryAccepts_truthful

/-- The helper remains unmatched, so she is not strictly better off. -/
theorem deviation_not_strictly_improves_helper :
    ¬ (truthful helper).lt (mechanism.assignment truthful helper)
      (mechanism.assignment deviation helper) := by
  rw [assignment_helper, assignment_helper]
  exact @lt_irrefl _ (truthful helper).toPreorder _

/-- The mechanism is **not strongly group strategy-proof**: the grand coalition's deviation makes
both sellers weakly better off and the beneficiary strictly better off. -/
theorem not_strongGroupStrategyProofOn_univ :
    ¬ mechanism.StrongGroupStrategyProofOn Set.univ := fun h ↦
  h truthful Set.univ deviation ⟨trivial, trivial, fun _ hs ↦ (hs trivial).elim⟩
    ⟨fun s _ ↦ deviation_weakly_improves s, beneficiary, trivial,
      deviation_strictly_improves_beneficiary⟩

/-- The two group properties differ on this feasible mechanism. -/
theorem weak_and_not_strong :
    mechanism.FeasibleOn Set.univ ∧ mechanism.WeakGroupStrategyProofOn Set.univ ∧
      ¬ mechanism.StrongGroupStrategyProofOn Set.univ :=
  ⟨feasibleOn_univ, weakGroupStrategyProofOn_univ, not_strongGroupStrategyProofOn_univ⟩

end MathEconLibExamples.Matching.WeakGroupStrategyProofness
