/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
import MathEconLib.Matching

/-!
# Attaining a target through the seller-optimal rule

Pin the public rule corollary and apply it to a capacity-one buyer with two sellers. The
admissible report domain is the singleton consisting of the reports for the one-contract target.
-/

namespace MathEconLibTest.Matching.TargetSellerOptimalOutcome

open MathEconLib.Choice MathEconLib.Matching MathEconLib.Matching.ProposerMechanism

section Pins

variable {B S X : Type*} (M : Market B S X) (D : Set (SellerPreferenceProfile M.seller))
    (hsub : ∀ P ∈ D,
      (Market.ofSellerPreferences M.buyer M.seller M.choiceB M.buyer_eq_of_mem P).Substitutable)
    (hcons : ∀ P ∈ D,
      (Market.ofSellerPreferences M.buyer M.seller M.choiceB M.buyer_eq_of_mem P).Consistent)
    {A : Set X} (hA : M.ManyToOneFeasible A)
    (hBuyer : ∀ b, M.choiceB b A = M.buyerSide b A)
    (hTarget : Market.targetSellerReports M.seller A ∈ D)

example :
    (ofSellerOptimal M.buyer M.seller M.choiceB M.buyer_eq_of_mem D hsub hcons).outcome
      (Market.targetSellerReports M.seller A) = A :=
  ofSellerOptimal_outcome_eq_target M D hsub hcons hA hBuyer hTarget

example :
    A ∈ (ofSellerOptimal M.buyer M.seller M.choiceB M.buyer_eq_of_mem D hsub hcons).outcome '' D :=
  target_mem_image_ofSellerOptimal_outcome M D hsub hcons hA hBuyer hTarget

end Pins

@[instance_reducible]
private def buyerOrder : LinearOrder (Option Bool) :=
  inferInstanceAs (LinearOrder (WithBot Bool))

private def buyerChoice : ChoiceFunction Bool :=
  ChoiceFunction.ofOptionLinearOrder buyerOrder

example : buyerChoice.UnitDemand :=
  ChoiceFunction.unitDemand_ofOptionLinearOrder buyerOrder

private noncomputable def market : Market Unit Bool Bool :=
  Market.ofSellerPreferences (fun _ ↦ ()) id (fun _ ↦ buyerChoice)
    (by intro b _ _ _; exact Subsingleton.elim _ _) (Market.targetSellerReports id ∅)

private def target : Set Bool := {true}

private noncomputable def domain : Set (SellerPreferenceProfile market.seller) :=
  {Market.targetSellerReports market.seller target}

private theorem target_feasible : market.ManyToOneFeasible target := by
  intro x hx y hy h
  exact h

private theorem buyer_accepts_target (b : Unit) :
    market.choiceB b target = market.buyerSide b target := by
  ext x
  constructor
  · intro hx
    exact ⟨buyerChoice.choose_subset target hx, Subsingleton.elim _ _⟩
  · rintro ⟨hx, _⟩
    have hxt : x = true := Set.mem_singleton_iff.mp hx
    subst x
    refine (ChoiceFunction.mem_ofOptionLinearOrder buyerOrder).mpr
      ⟨Set.mem_singleton _, (show (⊥ : WithBot Bool) ≤ (true : WithBot Bool) from bot_le), ?_⟩
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    exact @le_refl _ buyerOrder.toPreorder _

private noncomputable def reported (P : SellerPreferenceProfile market.seller) :
    Market Unit Bool Bool :=
  Market.ofSellerPreferences market.buyer market.seller market.choiceB market.buyer_eq_of_mem P

private theorem domain_consistent (P : SellerPreferenceProfile market.seller) (_ : P ∈ domain) :
    (reported P).Consistent :=
  ⟨fun _ ↦ ChoiceFunction.consistent_ofOptionLinearOrder buyerOrder,
    Market.consistent_choiceS_ofSellerPreferences _ _ _ _ P⟩

private theorem domain_substitutable (P : SellerPreferenceProfile market.seller) (hP : P ∈ domain) :
    (reported P).Substitutable :=
  ⟨fun _ ↦ ChoiceFunction.substitutable_ofOptionLinearOrder buyerOrder,
    Market.SellersUnitDemand.substitutable _
      (Market.sellersUnitDemand_ofSellerPreferences _ _ _ _ P) (domain_consistent P hP).2⟩

private noncomputable def rule : ProposerMechanism Unit Bool Bool :=
  ofSellerOptimal market.buyer market.seller market.choiceB market.buyer_eq_of_mem domain
    domain_substitutable domain_consistent

/-- The constructed report is admissible and the rule selects the sole target contract. -/
example : rule.outcome (Market.targetSellerReports market.seller target) = {true} :=
  ofSellerOptimal_outcome_eq_target market domain domain_substitutable domain_consistent
    target_feasible buyer_accepts_target (Set.mem_singleton _)

end MathEconLibTest.Matching.TargetSellerOptimalOutcome
