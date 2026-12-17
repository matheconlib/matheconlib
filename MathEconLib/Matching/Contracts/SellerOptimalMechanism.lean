/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Matching.Contracts.GroupStrategyProofness
public import MathEconLib.Matching.Contracts.StableFixedPoints

/-!
# The seller-optimal stable proposer mechanism

Fix the contract endpoints and the buyers' choices. At each admissible seller report profile,
the mechanism selects the seller-optimal stable allocation of the induced market. Substitutability
and irrelevance of rejected contracts are required at each admissible profile. Outside the report
domain the rule returns the empty allocation.

## Main definitions

* `ProposerMechanism.ofSellerOptimal`: the seller-optimal stable rule on the report domain.

## Main statements

* `ProposerMechanism.stable_ofSellerOptimal`: stability in the market induced by each admissible
  report.
* `ProposerMechanism.feasibleOn_ofSellerOptimal`: at most one contract per seller at every
  admissible profile.
-/

@[expose] public section

namespace MathEconLib.Matching.ProposerMechanism

open MathEconLib.Choice

variable {B S X : Type*}
variable (buyer : X → B) (seller : X → S) (choiceB : B → ChoiceFunction X)
    (hB : ∀ ⦃b Y x⦄, x ∈ choiceB b Y → buyer x = b)

variable (D : Set (SellerPreferenceProfile seller))
    (hsub : ∀ P ∈ D, (Market.ofSellerPreferences buyer seller choiceB hB P).Substitutable)
    (hcons : ∀ P ∈ D, (Market.ofSellerPreferences buyer seller choiceB hB P).Consistent)

open Classical in
/-- Select the seller-optimal stable allocation at each admissible report, and the empty
allocation at other reports. -/
noncomputable def ofSellerOptimal : ProposerMechanism B S X where
  buyer := buyer
  seller := seller
  choiceB := choiceB
  buyer_eq_of_mem := hB
  outcome P :=
    if hP : P ∈ D then
      (Market.ofSellerPreferences buyer seller choiceB hB P).sellerOptimal (hsub P hP) (hcons P hP)
    else ∅

/-- At an admissible profile the mechanism selects the market's seller-optimal allocation. -/
theorem ofSellerOptimal_outcome_eq {P : SellerPreferenceProfile seller} (hP : P ∈ D) :
    (ofSellerOptimal buyer seller choiceB hB D hsub hcons).outcome P =
      (Market.ofSellerPreferences buyer seller choiceB hB P).sellerOptimal
        (hsub P hP) (hcons P hP) := by
  simp [ofSellerOptimal, hP]

/-- The outcome at a report outside the domain is empty. -/
theorem ofSellerOptimal_outcome_eq_empty {P : SellerPreferenceProfile seller} (hP : P ∉ D) :
    (ofSellerOptimal buyer seller choiceB hB D hsub hcons).outcome P = ∅ := by
  simp [ofSellerOptimal, hP]

/-- The seller-optimal mechanism returns a stable allocation for each admissible report. -/
theorem stable_ofSellerOptimal {P : SellerPreferenceProfile seller} (hP : P ∈ D) :
    ((ofSellerOptimal buyer seller choiceB hB D hsub hcons).market P).Stable
      ((ofSellerOptimal buyer seller choiceB hB D hsub hcons).outcome P) := by
  rw [ofSellerOptimal_outcome_eq buyer seller choiceB hB D hsub hcons hP]
  exact (Market.ofSellerPreferences buyer seller choiceB hB P).stable_sellerOptimal
    (hsub P hP) (hcons P hP)

/-- Stability and unit-demand seller choices give feasibility on the report domain. -/
theorem feasibleOn_ofSellerOptimal :
    (ofSellerOptimal buyer seller choiceB hB D hsub hcons).FeasibleOn D :=
  fun P hP ↦ (stable_ofSellerOptimal buyer seller choiceB hB D hsub hcons hP).manyToOneFeasible _
    (Market.sellersUnitDemand_ofSellerPreferences buyer seller choiceB hB P)

end MathEconLib.Matching.ProposerMechanism
