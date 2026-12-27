/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Matching.Contracts.SellerOptimalMechanism
public import MathEconLib.Matching.Contracts.TargetSellerReports

/-!
# Targets attainable by the seller-optimal proposer rule

A feasible target that each buyer accepts from the target menu is uniquely stable under its
constructed seller reports. When those reports belong to the rule's domain, the seller-optimal
proposer mechanism therefore selects the target.

## Main statements

* `ProposerMechanism.ofSellerOptimal_outcome_eq_target` identifies the selected outcome.
* `ProposerMechanism.target_mem_image_ofSellerOptimal_outcome` gives membership in the image
  of the outcome function on the admissible domain.
-/

public section

namespace MathEconLib.Matching.ProposerMechanism

variable {B S X : Type*}
variable (M : Market B S X) (D : Set (SellerPreferenceProfile M.seller))
    (hsub : ∀ P ∈ D,
      (Market.ofSellerPreferences M.buyer M.seller M.choiceB M.buyer_eq_of_mem P).Substitutable)
    (hcons : ∀ P ∈ D,
      (Market.ofSellerPreferences M.buyer M.seller M.choiceB M.buyer_eq_of_mem P).Consistent)

/-- The seller-optimal rule at the constructed target reports selects `A` when the reports
are admissible, `A` is many-to-one feasible, and each buyer chooses her part of `A` from `A`. -/
theorem ofSellerOptimal_outcome_eq_target {A : Set X} (hA : M.ManyToOneFeasible A)
    (hBuyer : ∀ b, M.choiceB b A = M.buyerSide b A)
    (hTarget : Market.targetSellerReports M.seller A ∈ D) :
    (ofSellerOptimal M.buyer M.seller M.choiceB M.buyer_eq_of_mem D hsub hcons).outcome
      (Market.targetSellerReports M.seller A) = A :=
  (M.stable_withTargetSellerReports_iff hA hBuyer).mp
    (stable_ofSellerOptimal M.buyer M.seller M.choiceB M.buyer_eq_of_mem D hsub hcons hTarget)

/-- A feasible buyer–individually-rational target with admissible target reports is attained
by the seller-optimal rule on its report domain. -/
theorem target_mem_image_ofSellerOptimal_outcome {A : Set X} (hA : M.ManyToOneFeasible A)
    (hBuyer : ∀ b, M.choiceB b A = M.buyerSide b A)
    (hTarget : Market.targetSellerReports M.seller A ∈ D) :
    A ∈ (ofSellerOptimal M.buyer M.seller M.choiceB M.buyer_eq_of_mem D hsub hcons).outcome '' D :=
  ⟨Market.targetSellerReports M.seller A, hTarget,
    ofSellerOptimal_outcome_eq_target M D hsub hcons hA hBuyer hTarget⟩

end MathEconLib.Matching.ProposerMechanism
