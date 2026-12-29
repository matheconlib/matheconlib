/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Matching.Contracts.RosterAssignments
public import Mathlib.Order.SupClosed
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Set.Function

/-!
# Cutoff completions for a fixed ranking profile

Fix a family of assignments we want to keep stable. On an offer menu `Y`, a target
is **eligible** if all its contracts are in `Y`. If a substitutable hospital chooses
a term that a doctor prefers to the one in an eligible target, the term stays chosen
when offered alone alongside that target. The doctor would accept, giving a block.

This explains the direction of the cutoff. Among the offers of each doctor selected
by staffing, `rosterCompletion` keeps only terms weakly **worse for the doctor** than
their terms in every eligible target. With no eligible target it keeps them all.
Shrinking a menu can only remove targets and relax these restrictions.

The formula defines a choice rule for any family. To show that it actually fills
the selected roster and satisfies irrelevance of rejected contracts (IRC), assume
staffing IRC and `RosterAssignment.HasCutoffs`. Whenever a target is eligible,
there must be a least eligible target in the doctors' order. Its terms survive
the cutoff and remain available after any rejected offers are removed. For finite
families this condition is equivalent to closure under doctorwise meets, even
if there are infinitely many contracts.

To make this rule a completion of a particular hospital, also check that the
hospital keeps each target throughout its improvement interval. See
`rosterCompletion_isCompletionOf_of_fixedOnImprovements`.
-/

@[expose] public section

namespace MathEconLib.Matching

open MathEconLib.Choice

variable {S X : Type*} {seller : X → S} {R : ChoiceFunction S}
  [∀ i, LinearOrder {x : X // seller x = i}]

/-- For doctors selected by staffing, keep offers that do not improve on
any eligible target for the doctor. Without an attained cutoff, a selected
doctor can lose every offer. -/
def rosterCompletion (seller : X → S) (R : ChoiceFunction S)
    [∀ i, LinearOrder {x : X // seller x = i}]
    (T : Set (RosterAssignment seller (R (Set.range seller)))) : ChoiceFunction X where
  toFun Y := {x ∈ Y | seller x ∈ R (seller '' Y) ∧
    ∀ A ∈ T, A.terms ⊆ Y → ∀ i : R (Set.range seller), ∀ h : seller x = i.1,
      (⟨x, h⟩ : {y : X // seller y = i.1}) ≤ A i}
  choose_subset := fun _ _ hx ↦ hx.1

variable {T : Set (RosterAssignment seller (R (Set.range seller)))}

omit [∀ i, LinearOrder {x : X // seller x = i}] in
/-- A menu containing an assignment of the full roster selects that roster. -/
theorem roster_eq_of_terms_subset {Y : Set X} {A : RosterAssignment seller (R (Set.range seller))}
    (hR : R.Consistent) (hAY : A.terms ⊆ Y) : R (seller '' Y) = R (Set.range seller) := by
  apply hR _ (Set.image_subset_range _ _)
  rw [← A.image_terms]
  exact Set.image_mono hAY

namespace RosterAssignment

variable {W : Set S} {U : Set (RosterAssignment seller W)}

/-- Whenever a menu contains a target, it contains a target weakly worse for
every doctor than every other available target. The minimum must be attained. -/
def HasCutoffs (U : Set (RosterAssignment seller W)) : Prop :=
  ∀ ⦃Y : Set X⦄, (∃ A ∈ U, A.terms ⊆ Y) →
    ∃ K ∈ U, K.terms ⊆ Y ∧ ∀ A ∈ U, A.terms ⊆ Y → K ≤ A

/-- On the union of two targets, the cutoff must assign each doctor the
worse of their two terms. This direction needs no finiteness. -/
theorem HasCutoffs.infClosed (h : HasCutoffs U) : InfClosed U := by
  intro A hA B hB
  obtain ⟨K, hK, hKY, hbound⟩ :=
    h (Y := A.terms ∪ B.terms) ⟨A, hA, Set.subset_union_left⟩
  have he : K = A ⊓ B := by
    refine le_antisymm (le_inf (hbound A hA Set.subset_union_left)
      (hbound B hB Set.subset_union_right)) ?_
    intro i
    rcases hKY (K.term_mem_terms i) with ha | hb
    · have hi : A i = K i := Subtype.ext ((mem_terms_iff i (K i).2).mp ha)
      exact (inf_le_left : A i ⊓ B i ≤ A i).trans hi.le
    · have hi : B i = K i := Subtype.ext ((mem_terms_iff i (K i).2).mp hb)
      exact (inf_le_right : A i ⊓ B i ≤ B i).trans hi.le
  exact he ▸ hK

/-- For a finite target family a minimal eligible target is least by meet
closure. Finiteness of the contract type is unnecessary. -/
theorem hasCutoffs_iff_infClosed_of_finite (hfin : U.Finite) :
    HasCutoffs U ↔ InfClosed U := by
  refine ⟨HasCutoffs.infClosed, ?_⟩
  intro hU Y hY
  let V := {A ∈ U | A.terms ⊆ Y}
  have hV : V.Finite := hfin.subset (fun _ h ↦ h.1)
  obtain ⟨K, hK⟩ := hV.exists_minimal (show V.Nonempty from hY)
  refine ⟨K, hK.1.1, hK.1.2, fun A hA hAY ↦ ?_⟩
  have hKA : K ⊓ A ∈ V :=
    ⟨hU hK.1.1 hA, (K.terms_inf_subset A).trans (Set.union_subset hK.1.2 hAY)⟩
  exact (hK.2 hKA inf_le_left).trans inf_le_right

/-- With finite contracts every target family is finite. -/
theorem hasCutoffs_iff_infClosed [Finite X] : HasCutoffs U ↔ InfClosed U := by
  let : Finite (RosterAssignment seller W) := Finite.of_injective _ terms_injective
  exact hasCutoffs_iff_infClosed_of_finite (Set.toFinite U)

end RosterAssignment

/-- With finite contracts a nonempty collection of eligible targets from
a meet-closed family has a least element. -/
theorem exists_rosterCompletion_cutoff [Finite X] {Y : Set X}
    (hT : InfClosed T) (hY : ∃ A ∈ T, A.terms ⊆ Y) :
    ∃ K ∈ T, K.terms ⊆ Y ∧ ∀ A ∈ T, A.terms ⊆ Y → K ≤ A :=
  RosterAssignment.hasCutoffs_iff_infClosed.mpr hT hY

/-- If this menu hires the final roster, the terms of an available lower bound
of the eligible targets are kept. Other menus place no restriction on staffing. -/
theorem rosterCompletion_terms_subset {Y : Set X}
    {K : RosterAssignment seller (R (Set.range seller))}
    (hR : R (seller '' Y) = R (Set.range seller)) (hKY : K.terms ⊆ Y)
    (hbound : ∀ A ∈ T, A.terms ⊆ Y → K ≤ A) :
    K.terms ⊆ rosterCompletion seller R T Y := by
  rintro _ ⟨i, rfl⟩
  refine ⟨hKY (K.term_mem_terms i), ?_, ?_⟩
  · rw [hR, (K i).2]
    exact i.2
  · intro A hA hAY j hj
    have hij : i = j := Subtype.ext ((K i).2.symm.trans hj)
    subst j
    exact hbound A hA hAY i

/-- A contract is kept at an eligible least target's cutoff exactly when it is
offered to a roster doctor and is weakly worse than their cutoff term. -/
theorem mem_rosterCompletion_iff_of_cutoff {Y : Set X} {x : X}
    {K : RosterAssignment seller (R (Set.range seller))}
    (hR : R (seller '' Y) = R (Set.range seller)) (hKT : K ∈ T) (hKY : K.terms ⊆ Y)
    (hbound : ∀ A ∈ T, A.terms ⊆ Y → K ≤ A) :
    x ∈ rosterCompletion seller R T Y ↔
      x ∈ Y ∧ ∃ i : (R (Set.range seller)), ∃ h : seller x = i.1,
        (⟨x, h⟩ : {y : X // seller y = i.1}) ≤ K i := by
  constructor
  · rintro ⟨hx, hs, hle⟩
    rw [hR] at hs
    let i : (R (Set.range seller)) := ⟨seller x, hs⟩
    exact ⟨hx, i, rfl, hle K hKT hKY i rfl⟩
  · rintro ⟨hx, i, hi, hxi⟩
    refine ⟨hx, ?_, ?_⟩
    · rw [hR, hi]
      exact i.2
    · intro A hA hAY j hj
      have hji : j = i := Subtype.ext (hj.symm.trans hi)
      subst j
      exact hxi.trans (hbound A hA hAY i)

/-- On a target's improvement menu the cutoff keeps exactly that assignment.
The menu represents all doctors with contracts, so no staffing axiom is needed. -/
theorem rosterCompletion_eq_terms_on_improvementMenu
    {A : RosterAssignment seller (R (Set.range seller))} (hA : A ∈ T) :
    rosterCompletion seller R T A.improvementMenu = A.terms := by
  have hR : R (seller '' A.improvementMenu) = R (Set.range seller) := by
    rw [A.image_improvementMenu]
  have hbound (B : RosterAssignment seller (R (Set.range seller))) (_ : B ∈ T)
      (hB : B.terms ⊆ A.improvementMenu) : A ≤ B :=
    RosterAssignment.terms_subset_improvementMenu_iff.mp hB
  refine Set.Subset.antisymm ?_ (rosterCompletion_terms_subset hR
    A.terms_subset_improvementMenu hbound)
  intro x hx
  obtain ⟨hxY, i, hi, hxi⟩ :=
    (mem_rosterCompletion_iff_of_cutoff hR hA A.terms_subset_improvementMenu hbound).mp hx
  exact (RosterAssignment.mem_terms_iff i hi).mpr
    (congrArg Subtype.val (le_antisymm (hxY i hi) hxi))

/-- Shrinking a menu preserves a retained doctor's roster place and can only
remove targets that constrain their terms. -/
theorem rosterCompletion_substitutable (hR : R.Substitutable) :
    (rosterCompletion seller R T).Substitutable := by
  refine ChoiceFunction.substitutable_iff_chernoff.mpr ?_
  intro Y Z hYZ x hx
  exact ⟨hx.2, hR.mem_of_subset (Set.image_mono hYZ) hx.1.2.1 ⟨x, hx.2, rfl⟩,
    fun A hA hAY ↦ hx.1.2.2 A hA (hAY.trans hYZ)⟩

private theorem image_rosterCompletion (hR : R.Consistent) (hT : RosterAssignment.HasCutoffs T)
    (Y : Set X) :
    seller '' (rosterCompletion seller R T Y) = R (seller '' Y) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact hx.2.1
  · by_cases hY : ∃ A ∈ T, A.terms ⊆ Y
    · obtain ⟨K, _, hKY, hbound⟩ := hT hY
      have he := roster_eq_of_terms_subset hR hKY
      rw [he, ← K.image_terms]
      exact Set.image_mono (rosterCompletion_terms_subset he hKY hbound)
    · intro i hi
      obtain ⟨x, hx, rfl⟩ := R.choose_subset _ hi
      exact ⟨x, ⟨hx, hi, fun A hA hAY ↦ (hY ⟨A, hA, hAY⟩).elim⟩, rfl⟩

/-- Retaining the chosen terms retains both the selected roster and the least
eligible target, when a target is eligible. -/
theorem rosterCompletion_consistent_of_hasCutoffs (hR : R.Consistent)
    (hT : RosterAssignment.HasCutoffs T) :
    (rosterCompletion seller R T).Consistent := by
  intro Y V hDV hVY
  have hroster : R (seller '' V) = R (seller '' Y) := by
    apply hR _ (Set.image_mono hVY)
    rw [← image_rosterCompletion hR hT Y]
    exact Set.image_mono hDV
  apply Set.Subset.antisymm
  · intro x hx
    refine ⟨hVY hx.1, hroster ▸ hx.2.1, ?_⟩
    intro A hA hAY i hi
    obtain ⟨K, hKT, hKY, hbound⟩ := hT ⟨A, hA, hAY⟩
    have hKV := (rosterCompletion_terms_subset (roster_eq_of_terms_subset hR hKY)
      hKY hbound).trans hDV
    exact (hx.2.2 K hKT hKV i hi).trans (hbound A hA hAY i)
  · intro x hx
    exact ⟨hDV hx, hroster.symm ▸ hx.2.1, fun A hA hAV ↦ hx.2.2 A hA (hAV.trans hVY)⟩

/-- With finite contracts, meet closure supplies the cutoffs needed for IRC. -/
theorem rosterCompletion_consistent [Finite X] (hR : R.Consistent) (hT : InfClosed T) :
    (rosterCompletion seller R T).Consistent :=
  rosterCompletion_consistent_of_hasCutoffs hR (RosterAssignment.hasCutoffs_iff_infClosed.mpr hT)

/-- Under staffing IRC and attained cutoffs, it suffices that the hospital
keep each target throughout its improvement interval. When a target is
eligible, the rule keeps the least one's terms and any worse offers. If
the choice is feasible, no strictly worse offer could have been present.
The menu therefore lies in that least target's improvement interval. -/
theorem rosterCompletion_isCompletionOf_of_fixedOnImprovements {C : ChoiceFunction X}
    (hR : R.Consistent)
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y)) (hT : RosterAssignment.HasCutoffs T)
    (hFix : ∀ A ∈ T, A.FixedOnImprovements C) :
    C.IsCompletionOf seller (rosterCompletion seller R T) := by
  apply ChoiceFunction.isCompletionOf_iff_eq_of_injOn.mpr
  intro Y hD
  have hImage := image_rosterCompletion hR hT Y
  by_cases hY : ∃ A ∈ T, A.terms ⊆ Y
  · obtain ⟨K, hKT, hKY, hbound⟩ := hT hY
    have he := roster_eq_of_terms_subset hR hKY
    have hKD := rosterCompletion_terms_subset he hKY hbound
    have hYI : Y ⊆ K.improvementMenu := by
      intro x hx i hi
      rcases le_total (K i) (⟨x, hi⟩ : {y : X // seller y = i.1}) with h | h
      · exact h
      · have hxD := (mem_rosterCompletion_iff_of_cutoff he hKT hKY hbound).mpr ⟨hx, i, hi, h⟩
        exact le_of_eq (Subtype.ext (hD (hKD (K.term_mem_terms i)) hxD
          ((K i).2.trans hi.symm)))
    rw [hFix K hKT Y hKY hYI]
    exact (hD.image_eq_image_iff Set.Subset.rfl hKD).mp
      (hImage.trans (he.trans K.image_terms.symm))
  · have hCD : C Y ⊆ rosterCompletion seller R T Y := by
      intro x hx
      exact ⟨C.choose_subset Y hx, hRoster Y ▸ Set.mem_image_of_mem seller hx,
        fun A hA hAY ↦ (hY ⟨A, hA, hAY⟩).elim⟩
    exact (hD.image_eq_image_iff Set.Subset.rfl hCD).mp (hImage.trans (hRoster Y).symm)

/-- For an IRC hospital it suffices to check the largest menu in each
target's improvement interval. -/
theorem rosterCompletion_isCompletionOf [Finite X] {C : ChoiceFunction X}
    (hR : R.Consistent) (hC : C.Consistent)
    (hRoster : ∀ Y, seller '' (C Y) = R (seller '' Y)) (hT : InfClosed T)
    (hStable : ∀ A ∈ T, C A.improvementMenu = A.terms) :
    C.IsCompletionOf seller (rosterCompletion seller R T) :=
  rosterCompletion_isCompletionOf_of_fixedOnImprovements hR hRoster
    (RosterAssignment.hasCutoffs_iff_infClosed.mpr hT)
    (fun A hA ↦ (RosterAssignment.fixedOnImprovements_iff hC).mpr (hStable A hA))

end MathEconLib.Matching
