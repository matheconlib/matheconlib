/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Matching.Contracts.RosterAssignments
public import MathEconLib.Matching.Contracts.Completion

import Mathlib.Data.Set.Function

/-!
# Stability with term-independent hiring

The staffing rule `R` selects doctors from those represented on the menu. The hospital
`C` may choose their contract terms jointly. The final roster is the set selected when
all contracts are available. A menu is full if it represents the final roster. It is
feasible if it has at most one contract per doctor.

A stable assignment must be individually rational and admit no block. A block
consists of new contracts that the hospital and the doctors involved would all
accept when offered alongside the assignment. A doctor can switch contracts, so
a blocking test can present the hospital with several terms of one doctor.

Under staffing irrelevance of rejected contracts (IRC), every completion agrees with
`C` on feasible full menus and hires exactly the final roster there. Any missing
roster doctors could block together with one offer apiece. Once they are all present,
individual rationality rules out any extra hires. Staffing need not be substitutable.

For any hospital rule, the assignments stable under every completion are exactly
the originally stable assignments giving every employed doctor a favourite term.
The greatest unrestricted completion accepts any new offer to an incumbent, so
a better term would block by itself. Conversely, against a favourite assignment
only unemployed doctors could block. Their offers leave the menu feasible.

Under the staffing identity and staffing IRC this characterizes the intersection
as the favourite assignment of the final roster. If any member lacks a greatest
term, the intersection is empty.

The improvement menu contains incumbents' terms, all offers they prefer and every
offer to an unmatched doctor. Under hospital IRC, stability is equivalent to
choosing the assignment from this menu if the newly chosen terms are feasible
or if the hospital is substitutable. Every improvement menu represents all
doctors with contracts, including those outside the final roster.
-/

@[expose] public section

namespace MathEconLib.Matching

open MathEconLib.Choice

variable {S X : Type*} (seller : X → S)

/-- A full menu offers at least one term for every doctor selected from `Set.range seller`.
It may contain other doctors' terms. If the final roster is empty, every menu is full. -/
def RepresentsFinalRoster (seller : X → S) (R : ChoiceFunction S) (Y : Set X) : Prop :=
  R (Set.range seller) ⊆ seller '' Y

/-- The hospital makes the same choice after any set of rejected offers
is removed, provided each final-roster doctor still has an offer. This is
a restriction on contract choices. Staffing IRC instead compares sets of doctors. -/
def FullMenuIRC (seller : X → S) (R : ChoiceFunction S) (C : ChoiceFunction X) : Prop :=
  ∀ ⦃U V : Set X⦄, RepresentsFinalRoster seller R U → C V ⊆ U → U ⊆ V → C U = C V

variable {seller} {R : ChoiceFunction S} {C : ChoiceFunction X} in
/-- Global hospital IRC covers all deletions leaving a full menu. -/
theorem fullMenuIRC_of_consistent (hC : C.Consistent) : FullMenuIRC seller R C :=
  fun ⦃_ _⦄ _ hkeep hUV ↦ hC hkeep hUV

/-- Take all offered terms of every doctor selected by staffing. This choice
depends only on staffing and the menu, independently of doctor preferences. -/
def allRosterTerms (R : ChoiceFunction S) : ChoiceFunction X where
  toFun Y := {x ∈ Y | seller x ∈ R (seller '' Y)}
  choose_subset _ _ hx := hx.1

/-- Taking all terms of the selected doctors retains the original choices and adds
terms only for doctors already hired. This gives a completion without any IRC assumption. -/
theorem allRosterTerms_isCompletionOf {R : ChoiceFunction S} {C : ChoiceFunction X}
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y)) :
    C.IsCompletionOf seller (allRosterTerms seller R) := by
  apply ChoiceFunction.isCompletionOf_of_le_of_image_subset
  · intro Y x hx
    exact ⟨C.choose_subset _ hx, hRoster Y ▸ Set.mem_image_of_mem seller hx⟩
  · intro Y
    rw [hRoster]
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2

variable [∀ i, LinearOrder {x : X // seller x = i}]

/-- A doctor's chosen term remains greatest on any smaller menu retaining it.
This holds even when some infinite menus have no greatest term. -/
theorem rosterMarket_substitutable_choiceS (C : ChoiceFunction X) (i : S) :
    ((rosterMarket seller C).choiceS i).Substitutable := by
  apply ChoiceFunction.substitutable_iff_chernoff.mpr
  intro U V hUV x hx
  obtain ⟨_, hi, hmax⟩ := (mem_rosterMarket_choiceS_iff seller C).mp hx.1
  exact (mem_rosterMarket_choiceS_iff seller C).mpr
    ⟨hx.2, hi, fun y hy hiy ↦ hmax y (hUV hy) hiy⟩

variable {seller} in
/-- Every assignment stable under a substitutable completion is stable under the
original rule. This implication needs no staffing assumptions, IRC or finiteness. -/
theorem rosterMarket_stable_of_substitutable_completion {C D : ChoiceFunction X}
    (hComp : C.IsCompletionOf seller D) (hD : D.Substitutable)
    {A : Set X} (hA : (rosterMarket seller D).Stable A) : (rosterMarket seller C).Stable A :=
  (rosterMarket seller C).stable_of_withBuyerCompletions (fun _ ↦ D)
    (fun _ ↦ hComp) (fun _ ↦ hD) (rosterMarket_sellersUnitDemand seller C)
    (rosterMarket_substitutable_choiceS seller C) hA

private theorem rosterMarket_buyerSide (C : ChoiceFunction X) (b : Unit) (Y : Set X) :
    (rosterMarket seller C).buyerSide b Y = Y := by
  cases b
  ext x
  change x ∈ Y ∧ (() : Unit) = () ↔ x ∈ Y
  simp

private theorem rosterMarket_choiceS_eq_of_feasible (C : ChoiceFunction X) {Y : Set X}
    (hY : Set.InjOn seller Y) (i : S) :
    (rosterMarket seller C).choiceS i Y = (rosterMarket seller C).sellerSide i Y := by
  refine Market.ManyToOneFeasible.choiceS_eq_sellerSide (rosterMarket seller C) hY i
    (Market.choiceS_sellerSide_ofSellerPreferences _ _ _ _ _ i Y) ?_
  rintro x ⟨_, rfl⟩
  exact Market.mem_choiceS_singleton_ofSellerPreferences _ _ _ _ _ x
    (WithBot.bot_lt_coe (⟨x, rfl⟩ : {z : X // seller z = seller x}))

/-- Each employed doctor accepts their sole assigned term, and unassigned doctors
have no offers in the assignment. For a feasible assignment, individual rationality
therefore means that the hospital chooses the assignment itself. -/
theorem rosterMarket_indRational_iff_of_feasible (C : ChoiceFunction X) {Y : Set X}
    (hY : Set.InjOn seller Y) :
    (rosterMarket seller C).IndRational Y ↔ C Y = Y := by
  constructor
  · intro hIR
    have hB := hIR.1 ()
    rw [rosterMarket_buyerSide] at hB
    exact hB
  · intro hC
    refine ⟨?_, rosterMarket_choiceS_eq_of_feasible seller C hY⟩
    intro b
    rw [rosterMarket_buyerSide]
    exact hC

/-- If a hospital hires at least `W` on feasible menus representing `W`, every
stable assignment represents `W`. A block can offer one term per missing doctor,
even if infinitely many doctors are missing. -/
theorem rosterMarket_subset_image_of_stable {W : Set S} {F : ChoiceFunction X}
    (hW : W ⊆ Set.range seller)
    (hCover : ∀ Y, Set.InjOn seller Y → W ⊆ seller '' Y → W ⊆ seller '' F Y)
    {A : Set X} (hA : (rosterMarket seller F).Stable A) : W ⊆ seller '' A := by
  have hFeas : Set.InjOn seller A :=
    hA.manyToOneFeasible _ (rosterMarket_sellersUnitDemand seller F)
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
    rw [rosterMarket_choiceS_eq_of_feasible seller F hMenu]
    exact fun _ hx ↦ ⟨Or.inr hx.1, hx.2⟩

/-- If feasible menus covering `W` hire exactly `W`, every stable outcome employs
exactly those doctors. No restriction is needed on menus with repeated doctors. -/
theorem rosterMarket_image_eq_of_stable {W : Set S} {F : ChoiceFunction X}
    (hW : W ⊆ Set.range seller)
    (hExact : ∀ Y, Set.InjOn seller Y → W ⊆ seller '' Y → seller '' F Y = W)
    {A : Set X} (hA : (rosterMarket seller F).Stable A) : seller '' A = W := by
  have hFeas := hA.manyToOneFeasible _ (rosterMarket_sellersUnitDemand seller F)
  have hFull := rosterMarket_subset_image_of_stable seller hW
    (fun Y hY hf ↦ (hExact Y hY hf).ge) hA
  have he := hExact A hFeas hFull
  rwa [(rosterMarket_indRational_iff_of_feasible seller F hFeas).mp hA.1] at he

omit [∀ i, LinearOrder {x : X // seller x = i}] in
private theorem image_completion_of_feasible_full {R : ChoiceFunction S} {C D : ChoiceFunction X}
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y)) (hRIRC : R.Consistent)
    (hComp : C.IsCompletionOf seller D) (Y : Set X) (hY : Set.InjOn seller Y)
    (hf : R (Set.range seller) ⊆ seller '' Y) :
    seller '' D Y = R (Set.range seller) := by
  rw [hComp.eq_of_injOn_menu hY, hRoster, hRIRC hf (Set.image_subset_range seller Y)]

/-- Under staffing IRC, a stable outcome of any completion assigns one contract
to each final-roster doctor and none to other doctors. Staffing need not be substitutable. -/
theorem exists_rosterAssignment_of_stable {R : ChoiceFunction S} {C D : ChoiceFunction X}
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y)) (hRIRC : R.Consistent)
    (hComp : C.IsCompletionOf seller D) {A : Set X}
    (hA : (rosterMarket seller D).Stable A) :
    ∃ a : RosterAssignment seller (R (Set.range seller)), a.terms = A :=
  RosterAssignment.exists_terms_eq
    (hA.manyToOneFeasible _ (rosterMarket_sellersUnitDemand seller D))
    (rosterMarket_image_eq_of_stable seller (R.choose_subset _)
      (image_completion_of_feasible_full seller hRoster hRIRC hComp) hA)

variable {W : Set S}

/-- A feasible outcome is stable if the hospital keeps it from every menu between
the outcome and an upper menu containing every potential block. -/
theorem rosterMarket_stable_of_fixed_interval {F : ChoiceFunction X} {A U : Set X}
    (hA : Set.InjOn seller A) (hAU : A ⊆ U)
    (hFix : ∀ Y, A ⊆ Y → Y ⊆ U → F Y = A)
    (hBlocks : ∀ Z, (rosterMarket seller F).Blocks A Z → Z ⊆ U) :
    (rosterMarket seller F).Stable A := by
  refine ⟨(rosterMarket_indRational_iff_of_feasible seller F hA).mpr
    (hFix _ Set.Subset.rfl hAU), ?_⟩
  intro Z hZ
  obtain ⟨x, hx⟩ := hZ.1
  have hxB : x ∈ F (A ∪ Z) := hZ.2.2.1 () ⟨hx, rfl⟩
  rw [hFix _ Set.subset_union_left (Set.union_subset hAU (hBlocks Z hZ))] at hxB
  exact Set.disjoint_left.mp hZ.2.1 hx hxB

/-- No block can use a term outside the improvement menu. Hence a hospital
that keeps the assignment throughout this interval makes it stable, without IRC. -/
theorem rosterMarket_stable_of_fixedOnImprovements {C : ChoiceFunction X}
    {A : RosterAssignment seller W} (hFix : A.FixedOnImprovements C) :
    (rosterMarket seller C).Stable A.terms := by
  let M := rosterMarket seller C
  apply rosterMarket_stable_of_fixed_interval seller A.injOn_terms
    A.terms_subset_improvementMenu hFix
  intro Z hZ x hx
  rw [← rosterMarket_toBuyers_terms seller C A]
  have hxS := hZ.2.2.2 (seller x) (show x ∈ M.sellerSide (seller x) Z from ⟨hx, rfl⟩)
  have hS := rosterMarket_substitutable_choiceS seller C (seller x)
  exact hS.mem_of_subset (Set.insert_subset_iff.mpr ⟨Or.inr hx, Set.subset_union_left⟩)
    hxS (Set.mem_insert _ _)

/-- If an IRC hospital chooses the assignment from its improvement menu, the
assignment is stable. This direction needs no feasibility assumption on choices. -/
theorem rosterMarket_stable_terms_of_eq {C : ChoiceFunction X} (hIRC : C.Consistent)
    (A : RosterAssignment seller W) (hEq : C A.improvementMenu = A.terms) :
    (rosterMarket seller C).Stable A.terms :=
  rosterMarket_stable_of_fixedOnImprovements seller
    ((RosterAssignment.fixedOnImprovements_iff hIRC).mpr hEq)

/-- At a given assignment, only the newly chosen terms on its improvement menu
need to be feasible. If nonempty they form a block, since the hospital keeps
them by IRC and each affected doctor has just one new term to accept. -/
theorem rosterMarket_stable_terms_iff_of_feasible_new {C : ChoiceFunction X}
    (hIRC : C.Consistent) (A : RosterAssignment seller W)
    (hFeas : Set.InjOn seller (C A.improvementMenu \ A.terms)) :
    (rosterMarket seller C).Stable A.terms ↔ C A.improvementMenu = A.terms := by
  refine ⟨?_, rosterMarket_stable_terms_of_eq seller hIRC A⟩
  intro hA
  let M := rosterMarket seller C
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
      rw [← rosterMarket_toBuyers_terms seller C A] at hyU
      have hySmall : y ∈ M.choiceS i (insert y A.terms) := by
        rw [← hyS]
        exact hyU
      -- The block offers at most one new term to this doctor.
      obtain ⟨_, hi, hmax⟩ := (mem_rosterMarket_choiceS_iff seller C).mp hySmall
      refine (mem_rosterMarket_choiceS_iff seller C).mpr ⟨Or.inr hyZ, hi, ?_⟩
      intro z hz hzi
      refine hmax z ?_ hzi
      rcases hz with hzA | hzZ
      · exact Set.mem_insert_of_mem _ hzA
      · exact Set.mem_insert_iff.mpr (Or.inl (hFeas hzZ hyZ (hzi.trans hi.symm)))
  have hCA := (rosterMarket_indRational_iff_of_feasible seller C A.injOn_terms).mp hA.1
  exact (hIRC hSubset A.terms_subset_improvementMenu).symm.trans hCA

/-- For a feasible-valued IRC hospital, an assignment is stable exactly when it
is chosen from the improvement menu. -/
theorem rosterMarket_stable_terms_iff {C : ChoiceFunction X}
    (hFeas : ∀ Y, Set.InjOn seller (C Y)) (hIRC : C.Consistent)
    (A : RosterAssignment seller W) :
    (rosterMarket seller C).Stable A.terms ↔ C A.improvementMenu = A.terms :=
  rosterMarket_stable_terms_iff_of_feasible_new seller hIRC A
    ((hFeas _).mono Set.sdiff_subset)

/-- On any menu containing a stable assignment, a substitutable hospital can
choose no new term that a doctor would accept against that assignment. -/
theorem rosterMarket_choice_inter_improvementMenu_subset {D : ChoiceFunction X}
    (hSub : D.Substitutable) {A : RosterAssignment seller W}
    (hA : (rosterMarket seller D).Stable A.terms) {Y : Set X} (hAY : A.terms ⊆ Y) :
    D Y ∩ A.improvementMenu ⊆ A.terms := by
  rintro x ⟨hx, hi⟩
  apply (rosterMarket seller D).mem_of_stable_of_mem_choiceB hA () hSub hAY hx
  rwa [rosterMarket_toBuyers_terms]

/-- For a substitutable IRC hospital, stability is equivalent to choosing the
assignment from its improvement menu even if the hospital can choose multiple
terms of a doctor. -/
theorem rosterMarket_stable_terms_iff_of_substitutable {D : ChoiceFunction X}
    (hSub : D.Substitutable) (hIRC : D.Consistent) (A : RosterAssignment seller W) :
    (rosterMarket seller D).Stable A.terms ↔ D A.improvementMenu = A.terms := by
  refine ⟨?_, rosterMarket_stable_terms_of_eq seller hIRC A⟩
  intro hA
  have hSubset : D A.improvementMenu ⊆ A.terms := fun _ hx ↦
    rosterMarket_choice_inter_improvementMenu_subset seller hSub hA
      A.terms_subset_improvementMenu ⟨hx, D.choose_subset _ hx⟩
  exact (hIRC hSubset A.terms_subset_improvementMenu).symm.trans
    ((rosterMarket_indRational_iff_of_feasible seller D A.injOn_terms).mp hA.1)

/-! ## The assignments stable under every completion -/

variable {seller} in
/-- Each roster doctor receives a greatest term in their own ranking. This condition
makes sense on arbitrary contract types, including when a greatest term need not exist. -/
def RosterAssignment.IsFavourite (A : RosterAssignment seller W) : Prop :=
  ∀ i : W, ∀ x : {x : X // seller x = i.1}, x ≤ A i

/-- A block against a favourite assignment can employ only new doctors. Since
each accepts at most one offer, the enlarged menu is feasible. -/
private theorem feasible_of_favourite_block {F : ChoiceFunction X}
    {A : RosterAssignment seller W} (hTop : A.IsFavourite) {Z : Set X}
    (hBlock : (rosterMarket seller F).Blocks A.terms Z) :
    Set.InjOn seller (A.terms ∪ Z) ∧ ∀ x ∈ Z, seller x ∉ W := by
  obtain ⟨_, hDisj, _, hS⟩ := hBlock
  have hNew {x : X} (hx : x ∈ Z) : seller x ∉ W := by
    intro hi
    let i : W := ⟨seller x, hi⟩
    have hxS := hS (seller x) (show x ∈ (rosterMarket seller F).sellerSide (seller x) Z
      from ⟨hx, rfl⟩)
    obtain ⟨_, _, hmax⟩ := (mem_rosterMarket_choiceS_iff seller F).mp hxS
    have he : A i = (⟨x, rfl⟩ : {t : X // seller t = i.1}) :=
      le_antisymm (hmax _ (Or.inl (A.term_mem_terms i)) (A i).2) (hTop i _)
    exact Set.disjoint_left.mp hDisj hx ⟨i, congrArg Subtype.val he⟩
  have hOld {x : X} (hx : x ∈ A.terms) : seller x ∈ W :=
    A.image_terms ▸ Set.mem_image_of_mem seller hx
  have hFeas : Set.InjOn seller (A.terms ∪ Z) := by
    intro x hx y hy he
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact A.injOn_terms hx hy he
    · exact (hNew hy (he ▸ hOld hx)).elim
    · exact (hNew hx (he.symm ▸ hOld hy)).elim
    · exact rosterMarket_sellersUnitDemand seller F (seller x) (A.terms ∪ Z)
        (hS _ ⟨hx, rfl⟩) (hS _ ⟨hy, he.symm⟩)
  exact ⟨hFeas, fun _ hx ↦ hNew hx⟩

/-- If feasible full menus hire exactly the roster, giving every roster doctor their
favourite term is stable. Only unemployed doctors could offer a block, and their
offers would leave the enlarged menu feasible. -/
theorem rosterMarket_stable_of_isFavourite {F : ChoiceFunction X}
    (hExact : ∀ Y, Set.InjOn seller Y → W ⊆ seller '' Y → seller '' F Y = W)
    {A : RosterAssignment seller W} (hTop : A.IsFavourite) :
    (rosterMarket seller F).Stable A.terms := by
  have hChoice : F A.terms = A.terms :=
    (A.injOn_terms.image_eq_image_iff (F.choose_subset _) Set.Subset.rfl).mp
      ((hExact _ A.injOn_terms A.image_terms.ge).trans A.image_terms.symm)
  refine ⟨(rosterMarket_indRational_iff_of_feasible seller F A.injOn_terms).mpr hChoice, ?_⟩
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
theorem rosterMarket_stable_under_all_completions_iff_of_assignment {C : ChoiceFunction X}
    (A : RosterAssignment seller W) :
    (∀ D, C.IsCompletionOf seller D → (rosterMarket seller D).Stable A.terms) ↔
      (rosterMarket seller C).Stable A.terms ∧ A.IsFavourite := by
  constructor
  · intro h
    refine ⟨h C (ChoiceFunction.isCompletionOf_refl seller C), ?_⟩
    let D := ChoiceFunction.unrestrictedCompletion seller C
    have hA := h D (ChoiceFunction.isGreatest_unrestrictedCompletion seller C).1
    intro i x
    by_contra hNot
    have hxS : x.val ∈ (rosterMarket seller D).toBuyers A.terms := by
      rw [rosterMarket_toBuyers_terms]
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
    have hx := (rosterMarket seller D).not_blocking_singleton hA hxB hxS
    have he : A i = x := Subtype.ext ((RosterAssignment.mem_terms_iff i x.property).mp hx)
    exact hNot he.symm.le
  · rintro ⟨ha, ht⟩ D hD
    refine ⟨(rosterMarket_indRational_iff_of_feasible seller D A.injOn_terms).mpr
      ((hD.eq_of_injOn_menu A.injOn_terms).trans
        ((rosterMarket_indRational_iff_of_feasible seller C A.injOn_terms).mp ha.1)), ?_⟩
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
every completion exactly when it gives each final-roster doctor their favourite
term and employs no other doctors. If any such doctor lacks a greatest term,
there is no assignment stable under every completion. -/
theorem rosterMarket_stable_under_all_completions_iff {R : ChoiceFunction S} {C : ChoiceFunction X}
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y)) (hRIRC : R.Consistent) {Y : Set X} :
    (∀ D, C.IsCompletionOf seller D → (rosterMarket seller D).Stable Y) ↔
      ∃ A : RosterAssignment seller (R (Set.range seller)), A.terms = Y ∧ A.IsFavourite := by
  constructor
  · intro h
    have hC := ChoiceFunction.isCompletionOf_refl seller C
    obtain ⟨A, rfl⟩ := exists_rosterAssignment_of_stable seller hRoster hRIRC hC (h C hC)
    exact ⟨A, rfl, ((rosterMarket_stable_under_all_completions_iff_of_assignment seller A).mp h).2⟩
  · rintro ⟨A, rfl, hTop⟩ D hComp
    exact rosterMarket_stable_of_isFavourite seller
      (image_completion_of_feasible_full seller hRoster hRIRC hComp) hTop

variable [Finite X]

/-- With finitely many contracts, the intersection of all completions' stable sets
is the singleton consisting of the doctor-favourite assignment. No choice regularity
is imposed on the completions. -/
theorem rosterMarket_stable_under_all_completions_iff_eq_favourite
    {R : ChoiceFunction S} {C : ChoiceFunction X}
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y)) (hRIRC : R.Consistent) {Y : Set X} :
    (∀ D, C.IsCompletionOf seller D → (rosterMarket seller D).Stable Y) ↔
      Y = (RosterAssignment.favourite (R.choose_subset (Set.range seller))).terms := by
  rw [rosterMarket_stable_under_all_completions_iff seller hRoster hRIRC]
  constructor
  · rintro ⟨A, rfl, hTop⟩
    have he : A = RosterAssignment.favourite (R.choose_subset (Set.range seller)) :=
      le_antisymm (RosterAssignment.le_favourite _ A) (fun i ↦ hTop i _)
    rw [he]
  · rintro rfl
    exact ⟨_, rfl, RosterAssignment.le_favourite_apply _⟩

/-- With staffing IRC, giving each final-roster doctor their favourite term is
stable under any completion, even if that completion is neither substitutable nor IRC. -/
theorem rosterMarket_favourite_stable {R : ChoiceFunction S} {C D : ChoiceFunction X}
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y)) (hRIRC : R.Consistent)
    (hComp : C.IsCompletionOf seller D) :
    (rosterMarket seller D).Stable
      (RosterAssignment.favourite (R.choose_subset (Set.range seller))).terms :=
  (rosterMarket_stable_under_all_completions_iff_eq_favourite seller hRoster hRIRC).mpr
    rfl D hComp

/-- Under staffing IRC, the doctor-favourite assignment is stable under the original
hospital rule. This needs neither feasibility of hospital choices nor hospital IRC. -/
theorem rosterMarket_favourite_stable_original {R : ChoiceFunction S} {C : ChoiceFunction X}
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y)) (hRIRC : R.Consistent) :
    (rosterMarket seller C).Stable
      (RosterAssignment.favourite (R.choose_subset (Set.range seller))).terms :=
  rosterMarket_favourite_stable seller hRoster hRIRC (ChoiceFunction.isCompletionOf_refl seller C)

end MathEconLib.Matching
