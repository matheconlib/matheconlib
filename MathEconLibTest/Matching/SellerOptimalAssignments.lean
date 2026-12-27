/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
import MathEconLib.Matching

/-!
# Public seller-optimal assignment comparisons

The matching umbrella exposes the ordinal comparison for the seller-chosen order and the
comparison between the seller-optimal mechanism and any alternative stable at the same reports.
-/

namespace MathEconLibTest.Matching.SellerOptimalAssignments

open MathEconLib.Choice MathEconLib.Matching MathEconLib.Matching.ProposerMechanism

variable {B S X : Type*} (buyer : X → B) (seller : X → S) (C : B → ChoiceFunction X)
    (hsupport : ∀ ⦃b Y x⦄, x ∈ C b Y → buyer x = b)
    {P : SellerPreferenceProfile seller}

local notation "Mₚ" => Market.ofSellerPreferences buyer seller C hsupport P

example {A : Set X} (hA : (Mₚ).IndRational A) (s : S) :
    (P s).le none (Market.sellerAssignment seller A s) :=
  Market.none_le_sellerAssignment_of_indRational buyer seller C hsupport P hA s

example {A A' : Set X} (hA : (Mₚ).IndRational A) (hA' : (Mₚ).IndRational A') :
    (Mₚ).SellerChosen A A' ↔
      ∀ s, (P s).le (Market.sellerAssignment seller A' s) (Market.sellerAssignment seller A s) :=
  Market.sellerChosen_iff_le_sellerAssignment buyer seller C hsupport P hA hA'

example (D : Set (SellerPreferenceProfile seller))
    (hsub : ∀ Q ∈ D, (Market.ofSellerPreferences buyer seller C hsupport Q).Substitutable)
    (hcons : ∀ Q ∈ D, (Market.ofSellerPreferences buyer seller C hsupport Q).Consistent)
    (hP : P ∈ D) {A : Set X} (hA : (Mₚ).Stable A) (s : S) :
    (P s).le (Market.sellerAssignment seller A s)
      ((ofSellerOptimal buyer seller C hsupport D hsub hcons).assignment P s) :=
  le_assignment_of_stable_ofSellerOptimal buyer seller C hsupport D hsub hcons hP hA s

end MathEconLibTest.Matching.SellerOptimalAssignments
