/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Matching.Contracts.SellerOptimalMechanism
public import MathEconLib.Matching.Contracts.StableOrder

/-!
# Seller-optimal assignments with contracts

For markets induced by strict seller reports, the seller-chosen order on individually rational
allocations is the unanimous order on each seller's assigned contract or outside option.
Consequently the seller-optimal mechanism gives each seller a weakly best assignment among the
stable allocations at a fixed report profile.

## Main statements

* `Market.none_le_sellerAssignment_of_indRational`: a seller weakly prefers her individually
  rational assignment to the outside option.
* `Market.sellerChosen_iff_le_sellerAssignment`: the seller-chosen order agrees with the
  assignment comparisons.
* `ProposerMechanism.le_assignment_of_stable_ofSellerOptimal`: reported-stable optimality in the
  report's ordinal comparisons.
-/

@[expose] public section

namespace MathEconLib.Matching

open MathEconLib.Choice

variable {B S X : Type*}

namespace Market

private theorem optionBundle_sellerAssignment {seller : X → S} {A : Set X}
    (hA : Set.InjOn seller A) (s : S) :
    ChoiceFunction.optionBundle (sellerAssignment seller A s) =
      (Subtype.val : {x : X // seller x = s} → X) ⁻¹' A := by
  classical
  by_cases h : ∃ x ∈ A, seller x = s
  · obtain ⟨x, hx, hxs⟩ := h
    rw [sellerAssignment_eq_some hA ⟨x, hxs⟩ hx, ChoiceFunction.optionBundle_some]
    ext y
    rw [Set.mem_singleton_iff]
    exact ⟨fun e ↦ e.symm ▸ hx, fun hy ↦ Subtype.ext (hA hy hx (y.property.trans hxs.symm))⟩
  · rw [(sellerAssignment_eq_none_iff seller A s).2
      (fun x hx hxs ↦ h ⟨x, hx, hxs⟩), ChoiceFunction.optionBundle_none]
    ext y
    exact ⟨False.elim, fun hy ↦ h ⟨y, hy, y.property⟩⟩

variable (buyer : X → B) (seller : X → S) (choiceB : B → ChoiceFunction X)
    (hB : ∀ ⦃b Y x⦄, x ∈ choiceB b Y → buyer x = b)
    (P : SellerPreferenceProfile seller)

local notation "Mₚ" => ofSellerPreferences buyer seller choiceB hB P

/-- Under the reported preference, an individually rational assignment is at least as good as the
outside option. -/
theorem none_le_sellerAssignment_of_indRational {A : Set X}
    (hA : (Mₚ).IndRational A) (s : S) :
    (P s).le none (sellerAssignment seller A s) := by
  let := P s
  have hfeas := hA.manyToOneFeasible Mₚ
    (sellersUnitDemand_ofSellerPreferences buyer seller choiceB hB P)
  have hbundle := optionBundle_sellerAssignment (seller := seller) hfeas s
  cases h : sellerAssignment seller A s with
  | none => exact le_rfl
  | some x =>
      have hx : (x : X) ∈ A := by
        rw [h, ChoiceFunction.optionBundle_some] at hbundle
        change x ∈ (Subtype.val : {x : X // seller x = s} → X) ⁻¹' A
        rw [← hbundle]
        exact Set.mem_singleton x
      have hxc := (Mₚ).mem_choiceS_of_indRational hA hx
      change (x : X) ∈ (Mₚ).choiceS (seller x) A at hxc
      rw [x.property] at hxc
      let e := Function.Embedding.subtype (fun x ↦ seller x = s)
      change e x ∈ (ChoiceFunction.ofOptionLinearOrder (P s)).map e A at hxc
      exact ((ChoiceFunction.mem_ofOptionLinearOrder _).1
        ((ChoiceFunction.mem_map _ _).1 hxc)).2.1

private theorem some_eq_of_mem_optionBundle {α : Type*} {o : Option α} {x : α}
    (hx : x ∈ ChoiceFunction.optionBundle o) : some x = o := by
  cases o <;> simp_all

/-- The seller-chosen order compares individually rational outcomes by each seller's reported
preference over her assignments. The weak comparison runs from the second outcome to the first. -/
theorem sellerChosen_iff_le_sellerAssignment {A A' : Set X}
    (hA : (Mₚ).IndRational A) (hA' : (Mₚ).IndRational A') :
    (Mₚ).SellerChosen A A' ↔
      ∀ s, (P s).le (sellerAssignment seller A' s) (sellerAssignment seller A s) := by
  have hunit := sellersUnitDemand_ofSellerPreferences buyer seller choiceB hB P
  unfold SellerChosen
  apply forall_congr'
  intro s
  let := P s
  let e := Function.Embedding.subtype (fun x ↦ seller x = s)
  let a := sellerAssignment seller A s
  let a' := sellerAssignment seller A' s
  let bundle := (ChoiceFunction.optionBundle :
    Option {x : X // seller x = s} ↪ Set {x : X // seller x = s})
  have hb : bundle a = e ⁻¹' A := optionBundle_sellerAssignment
    (hA.manyToOneFeasible Mₚ hunit) s
  have hb' : bundle a' = e ⁻¹' A' := optionBundle_sellerAssignment
    (hA'.manyToOneFeasible Mₚ hunit) s
  have hmenu : e ⁻¹' (A ∪ A') = bundle a ∪ bundle a' := by
    rw [Set.preimage_union, hb, hb']
  have hbest : bundle (max a a') ⊆ e ⁻¹' (A ∪ A') := by
    rw [hmenu]
    rcases le_total a a' with h | h
    · rw [max_eq_right h]
      exact Set.subset_union_right
    · rw [max_eq_left h]
      exact Set.subset_union_left
  have hchoice : (Mₚ).choiceS s (A ∪ A') = e '' bundle (max a a') := by
    change e '' ChoiceFunction.ofBundleOrder (P s) bundle (e ⁻¹' (A ∪ A')) =
      e '' bundle (max a a')
    congr 1
    apply ChoiceFunction.ofBundleOrder_eq_of_max _ _ hbest
    intro o ho
    cases o with
    | none =>
        exact (none_le_sellerAssignment_of_indRational buyer seller choiceB hB P hA s).trans
          (le_max_left a a')
    | some x =>
        rw [hmenu] at ho
        have hx : x ∈ bundle a ∪ bundle a' := ho (by simp [bundle])
        rcases hx with hx | hx
        · rw [some_eq_of_mem_optionBundle hx]
          exact le_max_left a a'
        · rw [some_eq_of_mem_optionBundle hx]
          exact le_max_right a a'
  have hside : e '' bundle a = (Mₚ).sellerSide s A := by
    rw [hb]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, y.property⟩
    · rintro ⟨hx, hxs⟩
      exact ⟨⟨x, hxs⟩, hx, rfl⟩
  rw [hchoice, ← hside]
  constructor
  · intro h
    have hmax : max a a' = a := bundle.injective (e.injective.image_injective h)
    change a' ≤ a
    rw [← hmax]
    exact le_max_right a a'
  · intro h
    rw [max_eq_left h]

end Market

namespace ProposerMechanism

variable (buyer : X → B) (seller : X → S) (choiceB : B → ChoiceFunction X)
    (hB : ∀ ⦃b Y x⦄, x ∈ choiceB b Y → buyer x = b)
    (D : Set (SellerPreferenceProfile seller))
    (hsub : ∀ P ∈ D, (Market.ofSellerPreferences buyer seller choiceB hB P).Substitutable)
    (hcons : ∀ P ∈ D, (Market.ofSellerPreferences buyer seller choiceB hB P).Consistent)

/-- At an admissible report profile, each seller weakly prefers the mechanism's assignment
to her assignment in any allocation stable under those reports. -/
theorem le_assignment_of_stable_ofSellerOptimal {P : SellerPreferenceProfile seller}
    (hP : P ∈ D) {A : Set X} (hA : (Market.ofSellerPreferences buyer seller choiceB hB P).Stable A)
    (s : S) :
    (P s).le (Market.sellerAssignment seller A s)
      ((ofSellerOptimal buyer seller choiceB hB D hsub hcons).assignment P s) := by
  have hopt := stable_ofSellerOptimal buyer seller choiceB hB D hsub hcons hP
  apply (Market.sellerChosen_iff_le_sellerAssignment buyer seller choiceB hB P hopt.1 hA.1).1 _ s
  rw [ofSellerOptimal_outcome_eq buyer seller choiceB hB D hsub hcons hP]
  exact (Market.ofSellerPreferences buyer seller choiceB hB P).sellerChosen_sellerOptimal
    (hsub P hP) (hcons P hP) hA

end ProposerMechanism

end MathEconLib.Matching
