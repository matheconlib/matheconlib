/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Matching.Contracts.ContractAssignments
public import MathEconLib.Matching.Contracts.Completion

import Mathlib.Data.Set.Function

/-!
# Stability with term-independent hiring

The hiring rule `R` selects doctors from those represented on the menu. The hospital
`C` may choose their contract terms jointly. Write `W = R (Set.range seller)` for
the doctors chosen when all contracts are available. A menu covers `W` if every
member has an offer. It is feasible if it has at most one contract per doctor.

A stable assignment must be individually rational and admit no block. A block
consists of new contracts that the hospital and the doctors involved would all
accept when offered alongside the assignment. A doctor can switch contracts, so
a blocking test can present the hospital with several terms of one doctor.

Under staffing irrelevance of rejected contracts (IRC), every completion agrees with
`C` on feasible covering menus and hires exactly W there. Any missing
doctors in W could block together with one offer apiece. Once they are all present,
individual rationality rules out any extra hires. Staffing need not be substitutable.

For any hospital rule, the assignments stable under every completion are exactly
the originally stable assignments giving every employed doctor a favourite term.
The greatest unrestricted completion accepts any new offer to an incumbent, so
a better term would block by itself. Conversely, against a favourite assignment
only unemployed doctors could block. Their offers leave the menu feasible.

Under the staffing identity and staffing IRC this characterizes the intersection
as the favourite assignment of W. If any member lacks a greatest
term, the intersection is empty.

The improvement menu contains incumbents' terms, all offers they prefer and every
offer to an unmatched doctor. Under hospital IRC, stability is equivalent to
choosing the assignment from this menu if the newly chosen terms are feasible
or if the hospital is substitutable. Every improvement menu represents all
doctors with contracts, including those outside W.
-/

@[expose] public section

namespace MathEconLib.Matching

open MathEconLib.Choice

variable {S X : Type*} (seller : X → S)

/-- Take all offered terms of every doctor selected by staffing. This choice
depends only on staffing and the menu, independently of doctor preferences. -/
def allTermsOfChosenDoctors (R : ChoiceFunction S) : ChoiceFunction X where
  toFun Y := {x ∈ Y | seller x ∈ R (seller '' Y)}
  choose_subset _ _ hx := hx.1

/-- Taking all terms of the selected doctors retains the original choices and adds
terms only for doctors already hired. This gives a completion without any IRC assumption. -/
theorem allTermsOfChosenDoctors_isCompletionOf {R : ChoiceFunction S} {C : ChoiceFunction X}
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y)) :
    C.IsCompletionOf seller (allTermsOfChosenDoctors seller R) := by
  apply ChoiceFunction.isCompletionOf_of_le_of_image_subset
  · intro Y x hx
    exact ⟨C.choose_subset _ hx, hHiring Y ▸ Set.mem_image_of_mem seller hx⟩
  · intro Y
    rw [hHiring]
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2

variable [∀ i, LinearOrder {x : X // seller x = i}]

/-- A doctor's chosen term remains greatest on any smaller menu retaining it.
This holds even when some infinite menus have no greatest term. -/
theorem singleHospitalMarket_substitutable_choiceS (C : ChoiceFunction X) (i : S) :
    ((singleHospitalMarket seller C).choiceS i).Substitutable := by
  apply ChoiceFunction.substitutable_iff_chernoff.mpr
  intro U V hUV x hx
  obtain ⟨_, hi, hmax⟩ := (mem_singleHospitalMarket_choiceS_iff seller C).mp hx.1
  exact (mem_singleHospitalMarket_choiceS_iff seller C).mpr
    ⟨hx.2, hi, fun y hy hiy ↦ hmax y (hUV hy) hiy⟩

variable {seller} in
/-- Every assignment stable under a substitutable completion is stable under the
original rule. This implication needs no staffing assumptions, IRC or finiteness. -/
theorem singleHospitalMarket_stable_of_substitutable_completion {C D : ChoiceFunction X}
    (hComp : C.IsCompletionOf seller D) (hD : D.Substitutable)
    {A : Set X} (hA : (singleHospitalMarket seller D).Stable A) :
      (singleHospitalMarket seller C).Stable A :=
  (singleHospitalMarket seller C).stable_of_withBuyerCompletions (fun _ ↦ D)
    (fun _ ↦ hComp) (fun _ ↦ hD) (singleHospitalMarket_sellersUnitDemand seller C)
    (singleHospitalMarket_substitutable_choiceS seller C) hA

private theorem singleHospitalMarket_buyerSide (C : ChoiceFunction X) (b : Unit) (Y : Set X) :
    (singleHospitalMarket seller C).buyerSide b Y = Y := by
  cases b
  ext x
  change x ∈ Y ∧ (() : Unit) = () ↔ x ∈ Y
  simp

private theorem singleHospitalMarket_choiceS_eq_of_feasible (C : ChoiceFunction X) {Y : Set X}
    (hY : Set.InjOn seller Y) (i : S) :
    (singleHospitalMarket seller C).choiceS i Y =
      (singleHospitalMarket seller C).sellerSide i Y := by
  refine Market.ManyToOneFeasible.choiceS_eq_sellerSide (singleHospitalMarket seller C) hY i
    (Market.choiceS_sellerSide_ofSellerPreferences _ _ _ _ _ i Y) ?_
  rintro x ⟨_, rfl⟩
  exact Market.mem_choiceS_singleton_ofSellerPreferences _ _ _ _ _ x
    (WithBot.bot_lt_coe (⟨x, rfl⟩ : {z : X // seller z = seller x}))

/-- Each employed doctor accepts their sole assigned term, and unassigned doctors
have no offers in the assignment. For a feasible assignment, individual rationality
therefore means that the hospital chooses the assignment itself. -/
theorem singleHospitalMarket_indRational_iff_of_feasible (C : ChoiceFunction X) {Y : Set X}
    (hY : Set.InjOn seller Y) :
    (singleHospitalMarket seller C).IndRational Y ↔ C Y = Y := by
  constructor
  · intro hIR
    have hB := hIR.1 ()
    rw [singleHospitalMarket_buyerSide] at hB
    exact hB
  · intro hC
    refine ⟨?_, singleHospitalMarket_choiceS_eq_of_feasible seller C hY⟩
    intro b
    rw [singleHospitalMarket_buyerSide]
    exact hC

/-- If a hospital hires at least `W` on feasible menus representing `W`, every
stable assignment represents `W`. A block can offer one term per missing doctor,
even if infinitely many doctors are missing. -/
theorem singleHospitalMarket_subset_image_of_stable {W : Set S} {F : ChoiceFunction X}
    (hW : W ⊆ Set.range seller)
    (hCover : ∀ Y, Set.InjOn seller Y → W ⊆ seller '' Y → W ⊆ seller '' F Y)
    {A : Set X} (hA : (singleHospitalMarket seller F).Stable A) : W ⊆ seller '' A := by
  have hFeas : Set.InjOn seller A :=
    hA.manyToOneFeasible _ (singleHospitalMarket_sellersUnitDemand seller F)
  -- Extend A to a menu with one term per doctor who has any contract.
  obtain ⟨T, hAT, -, hT, hInj⟩ := hFeas.exists_subset_injOn_subset_range_eq (Set.subset_univ A)
  rw [Set.image_univ] at hT
  let Z := {z ∈ T | seller z ∈ W \ seller '' A}
  have hMenu : Set.InjOn seller (A ∪ Z) :=
    hInj.mono (Set.union_subset hAT (fun _ hz ↦ hz.1))
  have hFull : W ⊆ seller '' (A ∪ Z) := by
    intro i hi
    by_cases ha : i ∈ seller '' A
    · exact Set.image_mono Set.subset_union_left ha
    obtain ⟨z, hz, rfl⟩ : i ∈ seller '' T := hT.symm ▸ hW hi
    exact ⟨z, Or.inr ⟨hz, hi, ha⟩, rfl⟩
  intro i hi
  by_contra ha
  obtain ⟨z, hz, rfl⟩ : i ∈ seller '' T := hT.symm ▸ hW hi
  apply hA.2 Z
  refine ⟨⟨z, hz, hi, ha⟩, Set.disjoint_left.mpr (fun _ hx hm ↦
    hx.2.2 (Set.mem_image_of_mem seller hm)), ?_, ?_⟩
  · intro b x hx
    have hxZ : x ∈ Z := hx.1
    obtain ⟨t, ht, heq⟩ := hCover _ hMenu hFull hxZ.2.1
    exact hMenu (F.choose_subset _ ht) (Or.inr hxZ) heq ▸ ht
  · intro j
    rw [singleHospitalMarket_choiceS_eq_of_feasible seller F hMenu]
    exact fun _ hx ↦ ⟨Or.inr hx.1, hx.2⟩

/-- If feasible menus covering `W` hire exactly `W`, every stable outcome employs
exactly those doctors. No restriction is needed on menus with repeated doctors. -/
theorem singleHospitalMarket_image_eq_of_stable {W : Set S} {F : ChoiceFunction X}
    (hW : W ⊆ Set.range seller)
    (hExact : ∀ Y, Set.InjOn seller Y → W ⊆ seller '' Y → seller '' F Y = W)
    {A : Set X} (hA : (singleHospitalMarket seller F).Stable A) : seller '' A = W := by
  have hFeas := hA.manyToOneFeasible _ (singleHospitalMarket_sellersUnitDemand seller F)
  have hFull := singleHospitalMarket_subset_image_of_stable seller hW
    (fun Y hY hf ↦ (hExact Y hY hf).ge) hA
  have he := hExact A hFeas hFull
  rwa [(singleHospitalMarket_indRational_iff_of_feasible seller F hFeas).mp hA.1] at he

omit [∀ i, LinearOrder {x : X // seller x = i}] in
private theorem image_completion_of_feasible_cover {R : ChoiceFunction S} {C D : ChoiceFunction X}
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y)) (hRIRC : R.Consistent)
    (hComp : C.IsCompletionOf seller D) (Y : Set X) (hY : Set.InjOn seller Y)
    (hf : R (Set.range seller) ⊆ seller '' Y) :
    seller '' D Y = R (Set.range seller) := by
  rw [hComp.eq_of_injOn_menu hY, hHiring, hRIRC hf (Set.image_subset_range seller Y)]

/-- Under staffing IRC, a stable outcome of any completion assigns one contract
to each doctor in W and none to other doctors. Staffing need not be substitutable. -/
theorem exists_contractAssignment_of_stable {R : ChoiceFunction S} {C D : ChoiceFunction X}
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y)) (hRIRC : R.Consistent)
    (hComp : C.IsCompletionOf seller D) {A : Set X}
    (hA : (singleHospitalMarket seller D).Stable A) :
    ∃ a : ContractAssignment seller (R (Set.range seller)), a.terms = A :=
  ContractAssignment.exists_terms_eq
    (hA.manyToOneFeasible _ (singleHospitalMarket_sellersUnitDemand seller D))
    (singleHospitalMarket_image_eq_of_stable seller (R.choose_subset _)
      (image_completion_of_feasible_cover seller hHiring hRIRC hComp) hA)

variable {W : Set S}

/-- A feasible outcome is stable if the hospital keeps it from every menu between
the outcome and an upper menu containing every potential block. -/
theorem singleHospitalMarket_stable_of_fixed_interval {F : ChoiceFunction X} {A U : Set X}
    (hA : Set.InjOn seller A) (hAU : A ⊆ U)
    (hFix : ∀ Y, A ⊆ Y → Y ⊆ U → F Y = A)
    (hBlocks : ∀ Z, (singleHospitalMarket seller F).Blocks A Z → Z ⊆ U) :
    (singleHospitalMarket seller F).Stable A := by
  refine ⟨(singleHospitalMarket_indRational_iff_of_feasible seller F hA).mpr
    (hFix _ Set.Subset.rfl hAU), ?_⟩
  intro Z hZ
  obtain ⟨x, hx⟩ := hZ.1
  have hxB : x ∈ F (A ∪ Z) := hZ.2.2.1 () ⟨hx, rfl⟩
  rw [hFix _ Set.subset_union_left (Set.union_subset hAU (hBlocks Z hZ))] at hxB
  exact Set.disjoint_left.mp hZ.2.1 hx hxB

/-- No block can use a term outside the improvement menu. Hence a hospital
that keeps the assignment throughout this interval makes it stable, without IRC. -/
theorem singleHospitalMarket_stable_of_fixedOnImprovementInterval {C : ChoiceFunction X}
    {A : ContractAssignment seller W} (hFix : A.FixedOnImprovementInterval C) :
    (singleHospitalMarket seller C).Stable A.terms := by
  let M := singleHospitalMarket seller C
  apply singleHospitalMarket_stable_of_fixed_interval seller A.injOn_terms
    A.terms_subset_improvementMenu hFix
  intro Z hZ x hx
  rw [← singleHospitalMarket_toBuyers_terms seller C A]
  have hxS := hZ.2.2.2 (seller x) (show x ∈ M.sellerSide (seller x) Z from ⟨hx, rfl⟩)
  have hS := singleHospitalMarket_substitutable_choiceS seller C (seller x)
  exact hS.mem_of_subset (Set.insert_subset_iff.mpr ⟨Or.inr hx, Set.subset_union_left⟩)
    hxS (Set.mem_insert _ _)

/-- If an IRC hospital chooses the assignment from its improvement menu, the
assignment is stable. This direction needs no feasibility assumption on choices. -/
theorem singleHospitalMarket_stable_terms_of_eq {C : ChoiceFunction X} (hIRC : C.Consistent)
    (A : ContractAssignment seller W) (hEq : C A.improvementMenu = A.terms) :
    (singleHospitalMarket seller C).Stable A.terms :=
  singleHospitalMarket_stable_of_fixedOnImprovementInterval seller
    ((ContractAssignment.fixedOnImprovementInterval_iff hIRC).mpr hEq)

/-- At a given assignment, only the newly chosen terms on its improvement menu
need to be feasible. If nonempty they form a block, since the hospital keeps
them by IRC and each affected doctor has just one new term to accept. -/
theorem singleHospitalMarket_stable_terms_iff_of_feasible_new {C : ChoiceFunction X}
    (hIRC : C.Consistent) (A : ContractAssignment seller W)
    (hFeas : Set.InjOn seller (C A.improvementMenu \ A.terms)) :
    (singleHospitalMarket seller C).Stable A.terms ↔ C A.improvementMenu = A.terms := by
  refine ⟨?_, singleHospitalMarket_stable_terms_of_eq seller hIRC A⟩
  intro hA
  let M := singleHospitalMarket seller C
  let Z := C A.improvementMenu \ A.terms
  have hChoice : C (A.terms ∪ Z) = C A.improvementMenu := by
    apply hIRC
    · intro x hx
      by_cases hxA : x ∈ A.terms
      · exact Or.inl hxA
      · exact Or.inr ⟨hx, hxA⟩
    · exact Set.union_subset A.terms_subset_improvementMenu
        ((Set.sdiff_subset).trans (C.choose_subset _))
  have hSubset : C A.improvementMenu ⊆ A.terms := by
    intro x hx
    by_contra hxA
    have hxZ : x ∈ Z := ⟨hx, hxA⟩
    apply hA.2 Z
    refine ⟨⟨x, hxZ⟩, Set.disjoint_sdiff_left, ?_, ?_⟩
    · intro b y hy
      change y ∈ C (A.terms ∪ Z)
      rw [hChoice]
      exact hy.1.1
    · intro i y hy
      obtain ⟨hyZ, hyS⟩ := M.mem_sellerSide.mp hy
      have hyU : y ∈ A.improvementMenu := C.choose_subset _ hyZ.1
      rw [← singleHospitalMarket_toBuyers_terms seller C A] at hyU
      have hySmall : y ∈ M.choiceS i (insert y A.terms) := by
        rw [← hyS]
        exact hyU
      -- The block offers at most one new term to this doctor.
      obtain ⟨_, hi, hmax⟩ := (mem_singleHospitalMarket_choiceS_iff seller C).mp hySmall
      refine (mem_singleHospitalMarket_choiceS_iff seller C).mpr ⟨Or.inr hyZ, hi, ?_⟩
      intro z hz hzi
      refine hmax z ?_ hzi
      rcases hz with hzA | hzZ
      · exact Set.mem_insert_of_mem _ hzA
      · exact Set.mem_insert_iff.mpr (Or.inl (hFeas hzZ hyZ (hzi.trans hi.symm)))
  have hCA := (singleHospitalMarket_indRational_iff_of_feasible seller C A.injOn_terms).mp hA.1
  exact (hIRC hSubset A.terms_subset_improvementMenu).symm.trans hCA

/-- For a feasible-valued IRC hospital, an assignment is stable exactly when it
is chosen from the improvement menu. -/
theorem singleHospitalMarket_stable_terms_iff {C : ChoiceFunction X}
    (hFeas : ∀ Y, Set.InjOn seller (C Y)) (hIRC : C.Consistent)
    (A : ContractAssignment seller W) :
    (singleHospitalMarket seller C).Stable A.terms ↔ C A.improvementMenu = A.terms :=
  singleHospitalMarket_stable_terms_iff_of_feasible_new seller hIRC A
    ((hFeas _).mono Set.sdiff_subset)

/-- On any menu containing a stable assignment, a substitutable hospital can
choose no new term that a doctor would accept against that assignment. -/
theorem singleHospitalMarket_choice_inter_improvementMenu_subset {D : ChoiceFunction X}
    (hSub : D.Substitutable) {A : ContractAssignment seller W}
    (hA : (singleHospitalMarket seller D).Stable A.terms) {Y : Set X} (hAY : A.terms ⊆ Y) :
    D Y ∩ A.improvementMenu ⊆ A.terms := by
  rintro x ⟨hx, hi⟩
  apply (singleHospitalMarket seller D).mem_of_stable_of_mem_choiceB hA () hSub hAY hx
  rwa [singleHospitalMarket_toBuyers_terms]

/-- For a substitutable IRC hospital, stability is equivalent to choosing the
assignment from its improvement menu even if the hospital can choose multiple
terms of a doctor. -/
theorem singleHospitalMarket_stable_terms_iff_of_substitutable {D : ChoiceFunction X}
    (hSub : D.Substitutable) (hIRC : D.Consistent) (A : ContractAssignment seller W) :
    (singleHospitalMarket seller D).Stable A.terms ↔ D A.improvementMenu = A.terms := by
  refine ⟨?_, singleHospitalMarket_stable_terms_of_eq seller hIRC A⟩
  intro hA
  have hSubset : D A.improvementMenu ⊆ A.terms := fun _ hx ↦
    singleHospitalMarket_choice_inter_improvementMenu_subset seller hSub hA
      A.terms_subset_improvementMenu ⟨hx, D.choose_subset _ hx⟩
  exact (hIRC hSubset A.terms_subset_improvementMenu).symm.trans
    ((singleHospitalMarket_indRational_iff_of_feasible seller D A.injOn_terms).mp hA.1)

/-! ## The assignments stable under every completion -/

variable {seller} in
/-- A greatest assignment gives every employed doctor a greatest term.
For necessity, change just that doctor's contract. -/
theorem ContractAssignment.isTop_iff {A : ContractAssignment seller W} :
    IsTop A ↔ ∀ i : W, ∀ x : {x : X // seller x = i.1}, x ≤ A i := by
  classical
  constructor
  · intro h i x
    have hi := h (Function.update A i x) i
    simpa only [Function.update_self] using hi
  · exact fun h B i ↦ h i (B i)

/-- A block against a favourite assignment can employ only new doctors. Since
each accepts at most one offer, the enlarged menu is feasible. -/
private theorem feasible_of_favourite_block {F : ChoiceFunction X}
    {A : ContractAssignment seller W} (hTop : IsTop A) {Z : Set X}
    (hBlock : (singleHospitalMarket seller F).Blocks A.terms Z) :
    Set.InjOn seller (A.terms ∪ Z) ∧ ∀ x ∈ Z, seller x ∉ W := by
  obtain ⟨_, hDisj, _, hS⟩ := hBlock
  have hNew {x : X} (hx : x ∈ Z) : seller x ∉ W := by
    intro hi
    let i : W := ⟨seller x, hi⟩
    have hxS := hS (seller x) (show x ∈ (singleHospitalMarket seller F).sellerSide (seller x) Z
      from ⟨hx, rfl⟩)
    obtain ⟨_, _, hmax⟩ := (mem_singleHospitalMarket_choiceS_iff seller F).mp hxS
    have he : A i = (⟨x, rfl⟩ : {t : X // seller t = i.1}) :=
      le_antisymm (hmax _ (Or.inl (A.term_mem_terms i)) (A i).2)
        ((ContractAssignment.isTop_iff.mp hTop) i _)
    exact Set.disjoint_left.mp hDisj hx ⟨i, congrArg Subtype.val he⟩
  have hOld {x : X} (hx : x ∈ A.terms) : seller x ∈ W :=
    A.image_terms ▸ Set.mem_image_of_mem seller hx
  have hFeas : Set.InjOn seller (A.terms ∪ Z) := by
    intro x hx y hy he
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact A.injOn_terms hx hy he
    · exact (hNew hy (he ▸ hOld hx)).elim
    · exact (hNew hx (he.symm ▸ hOld hy)).elim
    · exact singleHospitalMarket_sellersUnitDemand seller F (seller x) (A.terms ∪ Z)
        (hS _ ⟨hx, rfl⟩) (hS _ ⟨hy, he.symm⟩)
  exact ⟨hFeas, fun _ hx ↦ hNew hx⟩

/-- If feasible menus covering W hire exactly W, giving every doctor in W their
favourite term is stable. Only unemployed doctors could offer a block, and their
offers would leave the enlarged menu feasible. -/
theorem singleHospitalMarket_stable_of_isTop {F : ChoiceFunction X}
    (hExact : ∀ Y, Set.InjOn seller Y → W ⊆ seller '' Y → seller '' F Y = W)
    {A : ContractAssignment seller W} (hTop : IsTop A) :
    (singleHospitalMarket seller F).Stable A.terms := by
  have hChoice : F A.terms = A.terms :=
    (A.injOn_terms.image_eq_image_iff (F.choose_subset _) Set.Subset.rfl).mp
      ((hExact _ A.injOn_terms A.image_terms.ge).trans A.image_terms.symm)
  refine ⟨(singleHospitalMarket_indRational_iff_of_feasible seller F A.injOn_terms).mpr hChoice, ?_⟩
  intro Z hZ
  obtain ⟨hFeas, hNew⟩ := feasible_of_favourite_block seller hTop hZ
  obtain ⟨⟨z, hz⟩, _, hB, _⟩ := hZ
  apply hNew z hz
  rw [← hExact _ hFeas (A.image_terms.ge.trans (Set.image_mono Set.subset_union_left))]
  exact ⟨z, hB () ⟨hz, rfl⟩, rfl⟩

/-- For an arbitrary hospital, an assignment survives every completion precisely
when it is originally stable and every employed doctor receives a greatest term.
The greatest unrestricted completion tests every possible upgrade. Conversely,
any block against such an assignment enlarges it to a feasible menu, where every
completion agrees with the original hospital. No staffing rule is required. -/
theorem singleHospitalMarket_stable_under_all_completions_iff_of_assignment {C : ChoiceFunction X}
    (A : ContractAssignment seller W) :
    (∀ D, C.IsCompletionOf seller D → (singleHospitalMarket seller D).Stable A.terms) ↔
      (singleHospitalMarket seller C).Stable A.terms ∧ IsTop A := by
  constructor
  · intro h
    refine ⟨h C (ChoiceFunction.isCompletionOf_refl seller C), ?_⟩
    let D := ChoiceFunction.unrestrictedCompletion seller C
    have hA := h D (ChoiceFunction.isGreatest_unrestrictedCompletion seller C).1
    apply ContractAssignment.isTop_iff.mpr
    intro i x
    by_contra hNot
    have hxS : x.val ∈ (singleHospitalMarket seller D).toBuyers A.terms := by
      rw [singleHospitalMarket_toBuyers_terms]
      intro j he
      have hji : j = i := Subtype.ext (he.symm.trans x.property)
      subst j
      exact le_of_not_ge hNot
    have hne : ¬ Set.InjOn seller (insert x.val A.terms) := by
      intro hf
      have he : x = A i := Subtype.ext
        (hf (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (A.term_mem_terms i))
          (x.property.trans (A i).property.symm))
      exact hNot he.le
    have hxB : x.val ∈ D (insert x.val A.terms) := by
      unfold D
      rw [ChoiceFunction.unrestrictedCompletion_eq_of_not_injOn C hne]
      exact Set.mem_insert _ _
    have hx := (singleHospitalMarket seller D).not_blocking_singleton hA hxB hxS
    have he : A i = x := Subtype.ext ((ContractAssignment.mem_terms_iff i x.property).mp hx)
    exact hNot he.symm.le
  · rintro ⟨ha, ht⟩ D hD
    refine ⟨(singleHospitalMarket_indRational_iff_of_feasible seller D A.injOn_terms).mpr
      ((hD.eq_of_injOn_menu A.injOn_terms).trans
        ((singleHospitalMarket_indRational_iff_of_feasible seller C A.injOn_terms).mp ha.1)), ?_⟩
    intro Z hZ
    have hf := (feasible_of_favourite_block seller ht hZ).1
    obtain ⟨hne, hd, hB, hS⟩ := hZ
    apply ha.2 Z
    refine ⟨hne, hd, ?_, hS⟩
    intro b
    change _ ⊆ C (A.terms ∪ Z)
    rw [← hD.eq_of_injOn_menu hf]
    exact hB b

/-- Under the staffing identity and staffing IRC, a contract set is stable under
every completion exactly when it gives each doctor in W their favourite
term and employs no other doctors. If any such doctor lacks a greatest term,
there is no assignment stable under every completion. -/
theorem singleHospitalMarket_stable_under_all_completions_iff
    {R : ChoiceFunction S} {C : ChoiceFunction X}
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y)) (hRIRC : R.Consistent) {Y : Set X} :
    (∀ D, C.IsCompletionOf seller D → (singleHospitalMarket seller D).Stable Y) ↔
      ∃ A : ContractAssignment seller (R (Set.range seller)), A.terms = Y ∧ IsTop A := by
  constructor
  · intro h
    have hC := ChoiceFunction.isCompletionOf_refl seller C
    obtain ⟨A, rfl⟩ := exists_contractAssignment_of_stable seller hHiring hRIRC hC (h C hC)
    exact ⟨A, rfl,
      ((singleHospitalMarket_stable_under_all_completions_iff_of_assignment seller A).mp h).2⟩
  · rintro ⟨A, rfl, hTop⟩ D hComp
    exact singleHospitalMarket_stable_of_isTop seller
      (image_completion_of_feasible_cover seller hHiring hRIRC hComp) hTop

variable [Finite X]

/-- With finitely many contracts, the intersection of all completions' stable sets
is the singleton consisting of the doctor-favourite assignment. No choice regularity
is imposed on the completions. -/
theorem singleHospitalMarket_stable_under_all_completions_iff_eq_favourite
    {R : ChoiceFunction S} {C : ChoiceFunction X}
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y)) (hRIRC : R.Consistent) {Y : Set X} :
    (∀ D, C.IsCompletionOf seller D → (singleHospitalMarket seller D).Stable Y) ↔
      Y = (ContractAssignment.favourite (R.choose_subset (Set.range seller))).terms := by
  rw [singleHospitalMarket_stable_under_all_completions_iff seller hHiring hRIRC]
  constructor
  · rintro ⟨A, rfl, hTop⟩
    have he : A = ContractAssignment.favourite (R.choose_subset (Set.range seller)) :=
      le_antisymm (ContractAssignment.le_favourite _ A) (hTop _)
    rw [he]
  · rintro rfl
    exact ⟨_, rfl, ContractAssignment.le_favourite _⟩

/-- With staffing IRC, giving each doctor in W their favourite term is
stable under any completion, even if that completion is neither substitutable nor IRC. -/
theorem singleHospitalMarket_favourite_stable {R : ChoiceFunction S} {C D : ChoiceFunction X}
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y)) (hRIRC : R.Consistent)
    (hComp : C.IsCompletionOf seller D) :
    (singleHospitalMarket seller D).Stable
      (ContractAssignment.favourite (R.choose_subset (Set.range seller))).terms :=
  (singleHospitalMarket_stable_under_all_completions_iff_eq_favourite seller hHiring hRIRC).mpr
    rfl D hComp

/-- Under staffing IRC, the doctor-favourite assignment is stable under the original
hospital rule. This needs neither feasibility of hospital choices nor hospital IRC. -/
theorem singleHospitalMarket_favourite_stable_original {R : ChoiceFunction S} {C : ChoiceFunction X}
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y)) (hRIRC : R.Consistent) :
    (singleHospitalMarket seller C).Stable
      (ContractAssignment.favourite (R.choose_subset (Set.range seller))).terms :=
  singleHospitalMarket_favourite_stable seller hHiring hRIRC
    (ChoiceFunction.isCompletionOf_refl seller C)

end MathEconLib.Matching
