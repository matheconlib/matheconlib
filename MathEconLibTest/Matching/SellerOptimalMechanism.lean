/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
import MathEconLib.Matching

/-!
# Public seller-optimal proposer mechanism

The matching umbrella exposes the seller-optimal mechanism and its outcome guarantees. In a
finite contract market, the buyer-side hypotheses suffice to construct a mechanism that is
stable and feasible at every strict seller report profile.
-/

namespace MathEconLibTest.Matching.SellerOptimalMechanism

open MathEconLib.Choice MathEconLib.Matching MathEconLib.Matching.ProposerMechanism

variable {B S X : Type*} (buyer : X → B) (seller : X → S) (C : B → ChoiceFunction X)
    (hsupport : ∀ ⦃b Y x⦄, x ∈ C b Y → buyer x = b)

section Domain

variable (D : Set (SellerPreferenceProfile seller))
    (hsub : ∀ P ∈ D, (Market.ofSellerPreferences buyer seller C hsupport P).Substitutable)
    (hcons : ∀ P ∈ D, (Market.ofSellerPreferences buyer seller C hsupport P).Consistent)

example (P : SellerPreferenceProfile seller) :
    (ofSellerOptimal buyer seller C hsupport D hsub hcons).market P =
      Market.ofSellerPreferences buyer seller C hsupport P := rfl

example (P : SellerPreferenceProfile seller) (hP : P ∈ D) :
    (ofSellerOptimal buyer seller C hsupport D hsub hcons).outcome P =
      (Market.ofSellerPreferences buyer seller C hsupport P).sellerOptimal
        (hsub P hP) (hcons P hP) :=
  ofSellerOptimal_outcome_eq buyer seller C hsupport D hsub hcons hP

example (P : SellerPreferenceProfile seller) (hP : P ∉ D) :
    (ofSellerOptimal buyer seller C hsupport D hsub hcons).outcome P = ∅ :=
  ofSellerOptimal_outcome_eq_empty buyer seller C hsupport D hsub hcons hP

example (P : SellerPreferenceProfile seller) (hP : P ∈ D) :
    (Market.ofSellerPreferences buyer seller C hsupport P).Stable
      ((ofSellerOptimal buyer seller C hsupport D hsub hcons).outcome P) :=
  stable_ofSellerOptimal buyer seller C hsupport D hsub hcons hP

example : (ofSellerOptimal buyer seller C hsupport D hsub hcons).FeasibleOn D :=
  feasibleOn_ofSellerOptimal buyer seller C hsupport D hsub hcons

end Domain

example [Finite X] (hBsub : ∀ b, (C b).Substitutable) (hBcons : ∀ b, (C b).Consistent) :
    ∃ Φ : ProposerMechanism B S X, Φ.buyer = buyer ∧ Φ.seller = seller ∧ Φ.choiceB = C ∧
      Φ.FeasibleOn Set.univ ∧ ∀ P, (Φ.market P).Stable (Φ.outcome P) := by
  have hcons (P : SellerPreferenceProfile seller) :
      (Market.ofSellerPreferences buyer seller C hsupport P).Consistent :=
    ⟨hBcons, Market.consistent_choiceS_ofSellerPreferences buyer seller C hsupport P⟩
  have hsub (P : SellerPreferenceProfile seller) :
      (Market.ofSellerPreferences buyer seller C hsupport P).Substitutable :=
    ⟨hBsub, Market.SellersUnitDemand.substitutable _
      (Market.sellersUnitDemand_ofSellerPreferences buyer seller C hsupport P) (hcons P).2⟩
  let Φ := ofSellerOptimal buyer seller C hsupport Set.univ
    (fun P _ ↦ hsub P) (fun P _ ↦ hcons P)
  refine ⟨Φ, rfl, rfl, rfl, ?_, ?_⟩
  · exact feasibleOn_ofSellerOptimal buyer seller C hsupport Set.univ
      (fun P _ ↦ hsub P) (fun P _ ↦ hcons P)
  · intro P
    exact stable_ofSellerOptimal buyer seller C hsupport Set.univ
      (fun P _ ↦ hsub P) (fun P _ ↦ hcons P) (Set.mem_univ P)

end MathEconLibTest.Matching.SellerOptimalMechanism
