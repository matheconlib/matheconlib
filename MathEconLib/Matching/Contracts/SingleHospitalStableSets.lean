/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Matching.Contracts.CutoffCompletion
public import MathEconLib.Matching.Contracts.SingleHospitalStability

/-!
# Exact stable sets at one ranking profile

Fix the doctors' rankings. The hiring rule `R` is substitutable and satisfies
irrelevance of rejected contracts (IRC). For example, it may fill a quota from
a fixed priority list. The hospital applies `R` to the doctors with offers, then
chooses their terms jointly. Its contract choices can violate IRC or contain
several terms of one doctor. Every stable outcome employs precisely the doctors
in `W`, where `W = R (Set.range seller)`.

## The finite benchmark

Assume finitely many contracts and a hospital that satisfies IRC and always
chooses at most one term per doctor. A family of assignments on this set of doctors
is the entire stable set of a substitutable IRC completion exactly when all
its members were originally stable, it contains the doctors' favourite assignment
and it is closed under doctorwise meets. The meet gives each doctor the worse
of their two terms. For the entire original stable set, only meet closure
needs to be checked.

## The general test

`singleHospital_attainable_stable_sets_iff_hasLeastAvailable` drops finiteness and both
restrictions on the hospital's contract choices. It keeps the staffing assumptions.

* Each target must remain chosen by the hospital as any subset of improving offers
  is added. A substitutable completion could not choose a new improving term without
  creating a block, and feasibility then forces agreement with the hospital.
* The family must include the doctors' favourite assignment if it exists, since
  that assignment survives every completion.
* Whenever a menu contains some target, it must contain a least target among those
  available. The coordinatewise worst terms must be attained together in a target.
  For finite families this is precisely meet closure.

These tests ensure both that every target survives and that the cutoff rule in
`CutoffCompletion` gives no additional stable assignments. The last condition
matters even when each doctor has a favourite. An infinite family can be closed
under binary meets and still have no least member.

If the hospital satisfies IRC on covering menus, any substitutable completion preserving
all original stable outcomes can be replaced by a substitutable IRC completion
with exactly that stable set. The original hospital need not choose feasibly.

The single-hospital stable-set characterization in this module was developed for
an in-preparation writeup on substitute completions and stable outcomes.
-/

@[expose] public section

namespace MathEconLib.Matching

open MathEconLib.Choice

variable {X S : Type*} {seller : X → S}
  [∀ i, LinearOrder {x : X // seller x = i}] [Finite X]
variable {R : ChoiceFunction S} {C D : ChoiceFunction X}

-- Take the union of the eligible targets' improvement menus. Each chosen term
-- must be an incumbent in a target that offers it, and weakly worse for its
-- doctor than every eligible incumbent. Thus the minimum is attained even
-- for an infinite family. Its improvement menu is precisely that union.
omit [Finite X] in
private theorem hasLeastAvailable_of_stable
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y))
    (hComp : C.IsCompletionOf seller D) (hD : D.Substitutable)
    {T : Set (ContractAssignment seller (R (Set.range seller)))}
    (hStable : ∀ A ∈ T, (singleHospitalMarket seller D).Stable A.terms)
    (hMem : ∀ K : ContractAssignment seller (R (Set.range seller)),
      D K.improvementMenu = K.terms → K ∈ T) :
    ContractAssignment.HasLeastAvailable T := by
  rintro Y ⟨P, hP, hPY⟩
  let W := R (Set.range seller)
  let V := {x | ∃ A ∈ T, A.terms ⊆ Y ∧ x ∈ A.improvementMenu}
  have inc (A : ContractAssignment seller W) (hA : A ∈ T) (hAY : A.terms ⊆ Y) :
      A.improvementMenu ⊆ V :=
    fun _ hx ↦ ⟨A, hA, hAY, hx⟩
  have reject (A : ContractAssignment seller W) (hA : A ∈ T) (hAY : A.terms ⊆ Y) :
      D V ∩ A.improvementMenu ⊆ A.terms :=
    singleHospitalMarket_choice_inter_improvementMenu_subset seller hD (hStable A hA)
      (A.terms_subset_improvementMenu.trans (inc A hA hAY))
  have source {x} (hx : x ∈ D V) : ∃ A ∈ T, A.terms ⊆ Y ∧ x ∈ A.terms := by
    obtain ⟨A, hA, hAY, hi⟩ := D.choose_subset _ hx
    exact ⟨A, hA, hAY, reject A hA hAY ⟨hx, hi⟩⟩
  have bound {x} (hx : x ∈ D V) (A : ContractAssignment seller W) (hA : A ∈ T)
      (hAY : A.terms ⊆ Y) (i : W) (hi : seller x = i.1) :
      (⟨x, hi⟩ : {z : X // seller z = i.1}) ≤ A i := by
    by_contra hn
    have ht := (ContractAssignment.mem_improvementMenu_sdiff_terms_iff (A := A) i hi).mpr
      (lt_of_not_ge hn)
    exact ht.2 (reject A hA hAY ⟨hx, ht.1⟩)
  have hf : Set.InjOn seller (D V) := by
    intro x hx y hy he
    obtain ⟨A, hA, hAY, i, rfl⟩ := source hx
    obtain ⟨B, hB, hBY, j, rfl⟩ := source hy
    have hij : i = j := Subtype.ext ((A i).2.symm.trans (he.trans (B j).2))
    subst j
    have hAB : A i = B i := le_antisymm (bound hx B hB hBY i (A i).2)
      (bound hy A hA hAY i (B i).2)
    exact congrArg Subtype.val hAB
  have hfull : seller '' V = Set.range seller :=
    Set.Subset.antisymm (Set.image_subset_range _ _)
      (P.image_improvementMenu.ge.trans (Set.image_mono (inc P hP hPY)))
  have him : seller '' D V = R (Set.range seller) := by
    rw [hComp.eq_of_injOn hf, hHiring, hfull]
  obtain ⟨K, hK⟩ := ContractAssignment.exists_terms_eq hf him
  have hKY : K.terms ⊆ Y := by
    intro x hx
    obtain ⟨A, _, hAY, ha⟩ := source (hK.le hx)
    exact hAY ha
  have hbound (A : ContractAssignment seller W) (hA : A ∈ T) (hAY : A.terms ⊆ Y) : K ≤ A :=
    fun i ↦ bound (hK.le (K.term_mem_terms i)) A hA hAY i (K i).2
  refine ⟨K, ⟨hMem K ?_, hKY⟩, fun A hA ↦ hbound A hA.1 hA.2⟩
  have he : K.improvementMenu = V := by
    apply Set.Subset.antisymm
    · intro x hx
      by_cases hs : seller x ∈ R (Set.range seller)
      · let i : R (Set.range seller) := ⟨seller x, hs⟩
        obtain ⟨A, hA, hAY, ha⟩ := source (hK.le (K.term_mem_terms i))
        have hei : A i = K i := Subtype.ext ((ContractAssignment.mem_terms_iff i (K i).2).mp ha)
        apply inc A hA hAY
        intro j hj
        have hji : j = i := Subtype.ext hj.symm
        subst j
        rw [hei]
        exact hx i rfl
      · exact inc P hP hPY (fun i hi ↦ (hs (hi ▸ i.property)).elim)
    · rintro x ⟨A, hA, hAY, hx⟩
      exact ContractAssignment.improvementMenu_antitone (hbound A hA hAY) hx
  rw [he, hK]

omit [Finite X] in
/-- If an assignment on `R (Set.range seller)` is stable under a substitutable completion,
the original hospital must keep it throughout its improvement interval.
The largest menu represents every doctor with a contract, so staffing pins
down the choice there. Substitutability retains the incumbents on smaller
menus and stability rules out any extra terms. No IRC assumption is needed. -/
theorem singleHospitalMarket_fixedOnImprovementInterval_of_stable_completion
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y))
    (hComp : C.IsCompletionOf seller D) (hDSub : D.Substitutable)
    {A : ContractAssignment seller (R (Set.range seller))}
    (hA : (singleHospitalMarket seller D).Stable A.terms) :
    A.FixedOnImprovementInterval C := by
  have hsub (Y) (hAY : A.terms ⊆ Y) (hY : Y ⊆ A.improvementMenu) : D Y ⊆ A.terms :=
    fun _ hx ↦ singleHospitalMarket_choice_inter_improvementMenu_subset seller hDSub hA hAY
      ⟨hx, hY (D.choose_subset _ hx)⟩
  have hBig : D A.improvementMenu = A.terms := by
    have hs := hsub _ A.terms_subset_improvementMenu Set.Subset.rfl
    apply (A.injOn_terms.image_eq_image_iff hs Set.Subset.rfl).mp
    rw [hComp.eq_of_injOn (A.injOn_terms.mono hs), hHiring, A.image_improvementMenu,
      A.image_terms]
  intro Y hAY hY
  have hs := hsub Y hAY hY
  rw [← hComp.eq_of_injOn (A.injOn_terms.mono hs)]
  exact Set.Subset.antisymm hs fun _ hx ↦ hDSub.mem_of_subset hY (hBig.symm ▸ hx) (hAY hx)

omit [Finite X] in
/-- Exact attainability on arbitrary contract types. The hospital must keep
each target throughout its improvement interval. Every favourite assignment
must be included, and every menu containing a target must have a least eligible
target. If a doctor in W has no greatest term, there is no favourite to include. -/
theorem singleHospital_attainable_stable_sets_iff_hasLeastAvailable
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y))
    (hRSub : R.Substitutable) (hRIRC : R.Consistent)
    (T : Set (ContractAssignment seller (R (Set.range seller)))) :
    (∃ D : ChoiceFunction X, C.IsCompletionOf seller D ∧ D.Substitutable ∧ D.Consistent ∧
      {A | (singleHospitalMarket seller D).Stable A} = ContractAssignment.terms '' T) ↔
    (∀ A ∈ T, A.FixedOnImprovementInterval C) ∧
      (∀ A : ContractAssignment seller (R (Set.range seller)), IsTop A → A ∈ T) ∧
      ContractAssignment.HasLeastAvailable T := by
  constructor
  · rintro ⟨D, hComp, hDSub, hDIRC, hEq⟩
    have stable_of_mem {A : ContractAssignment seller (R (Set.range seller))}
        (hA : A ∈ T) : (singleHospitalMarket seller D).Stable A.terms := by
      have hmem : A.terms ∈ ContractAssignment.terms '' T := ⟨A, hA, rfl⟩
      rwa [← hEq] at hmem
    have mem_of_stable {A : ContractAssignment seller (R (Set.range seller))}
        (hA : (singleHospitalMarket seller D).Stable A.terms) : A ∈ T := by
      have hmem : A.terms ∈ {Y | (singleHospitalMarket seller D).Stable Y} := hA
      rw [hEq] at hmem
      obtain ⟨B, hB, hBA⟩ := hmem
      exact ContractAssignment.terms_injective hBA ▸ hB
    refine ⟨fun _ hA ↦ singleHospitalMarket_fixedOnImprovementInterval_of_stable_completion
      hHiring hComp hDSub (stable_of_mem hA), ?_, ?_⟩
    · intro A hTop
      exact mem_of_stable
        ((singleHospitalMarket_stable_under_all_completions_iff seller hHiring hRIRC).mpr
        ⟨A, rfl, hTop⟩ D hComp)
    · exact hasLeastAvailable_of_stable hHiring hComp hDSub (fun _ hA ↦ stable_of_mem hA)
        (fun _ he ↦ mem_of_stable (singleHospitalMarket_stable_terms_of_eq seller hDIRC _ he))
  · rintro ⟨hStable, hTop, hT⟩
    let D := cutoffCompletion seller R T
    have hDSub : D.Substitutable := cutoffCompletion_substitutable hRSub
    have hDIRC : D.Consistent := cutoffCompletion_consistent_of_hasLeastAvailable hRIRC hT
    have hComp : C.IsCompletionOf seller D :=
      cutoffCompletion_isCompletionOf_of_fixedOnImprovementInterval hRIRC hHiring hT hStable
    refine ⟨D, hComp, hDSub, hDIRC, Set.Subset.antisymm ?_ ?_⟩
    · intro Y hY
      obtain ⟨A, rfl⟩ :=
        exists_contractAssignment_of_stable seller hHiring hRIRC hComp hY
      have hEq := (singleHospitalMarket_stable_terms_iff_of_substitutable seller
        hDSub hDIRC A).mp hY
      by_cases hY : ∃ K ∈ T, K.terms ⊆ A.improvementMenu
      · obtain ⟨K, hK, hKY, hbound⟩ := hT.exists_least hY
        have hKA : K.terms ⊆ A.terms := by
          rw [← hEq]
          exact cutoffCompletion_terms_subset (by rw [A.image_improvementMenu]) hKY hbound
        exact ⟨K, hK, (A.injOn_terms.image_eq_image_iff hKA Set.Subset.rfl).mp
          (K.image_terms.trans A.image_terms.symm)⟩
      -- Without a cutoff all offered terms of doctors in W are chosen.
      · refine ⟨A, hTop A ?_, rfl⟩
        apply ContractAssignment.isTop_iff.mpr
        intro i x
        by_contra hn
        have hx := (ContractAssignment.mem_improvementMenu_sdiff_terms_iff
          (A := A) (x := x.1) i x.2).mpr (lt_of_not_ge hn)
        apply hx.2
        rw [← hEq]
        refine ⟨hx.1, ?_, fun B hB hBY ↦ (hY ⟨B, hB, hBY⟩).elim⟩
        rw [A.image_improvementMenu, x.2]
        exact i.2
    · rintro Y ⟨A, hA, rfl⟩
      exact singleHospitalMarket_stable_terms_of_eq seller hDIRC A
        (cutoffCompletion_eq_terms_on_improvementMenu hA)

/-- Exact attainability with finite contracts and the given staffing rule.
A target family must contain the favourite and be closed under meets. The
hospital must choose each target on its entire improvement interval. These
conditions suffice even if the hospital violates IRC or chooses several terms
of one doctor. Equality of stable sets rules out additional stable outcomes. -/
theorem singleHospital_attainable_stable_sets_iff_fixedOnImprovementInterval
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y))
    (hRSub : R.Substitutable) (hRIRC : R.Consistent)
    (T : Set (ContractAssignment seller (R (Set.range seller)))) :
    (∃ D : ChoiceFunction X, C.IsCompletionOf seller D ∧ D.Substitutable ∧ D.Consistent ∧
      {A | (singleHospitalMarket seller D).Stable A} = ContractAssignment.terms '' T) ↔
    (∀ A ∈ T, A.FixedOnImprovementInterval C) ∧
      ContractAssignment.favourite (R.choose_subset (Set.range seller)) ∈ T ∧ InfClosed T := by
  rw [singleHospital_attainable_stable_sets_iff_hasLeastAvailable hHiring hRSub hRIRC T,
    ContractAssignment.hasLeastAvailable_iff_infClosed]
  refine and_congr Iff.rfl (and_congr ?_ Iff.rfl)
  constructor
  · exact fun h ↦ h _ (ContractAssignment.le_favourite _)
  · intro h A hA
    have he : A = ContractAssignment.favourite (R.choose_subset (Set.range seller)) :=
      le_antisymm (ContractAssignment.le_favourite _ A) (hA _)
    exact he.symm ▸ h

/-- With hospital IRC, original stability characterizes eligible targets if
the new contracts chosen on each target's improvement menu are feasible. -/
theorem singleHospital_attainable_stable_sets_iff_of_feasible_new
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y))
    (hRSub : R.Substitutable) (hRIRC : R.Consistent) (hCIRC : C.Consistent)
    (T : Set (ContractAssignment seller (R (Set.range seller))))
    (hFeas : ∀ A ∈ T, Set.InjOn seller (C A.improvementMenu \ A.terms)) :
    (∃ D : ChoiceFunction X, C.IsCompletionOf seller D ∧ D.Substitutable ∧ D.Consistent ∧
      {A | (singleHospitalMarket seller D).Stable A} = ContractAssignment.terms '' T) ↔
    (∀ A ∈ T, (singleHospitalMarket seller C).Stable A.terms) ∧
      ContractAssignment.favourite (R.choose_subset (Set.range seller)) ∈ T ∧ InfClosed T := by
  rw [singleHospital_attainable_stable_sets_iff_fixedOnImprovementInterval hHiring hRSub hRIRC T]
  refine and_congr ?_ Iff.rfl
  exact forall_congr' fun A ↦ forall_congr' fun hA ↦
    (ContractAssignment.fixedOnImprovementInterval_iff hCIRC).trans
      (singleHospitalMarket_stable_terms_iff_of_feasible_new seller hCIRC A (hFeas A hA)).symm

/-- For a feasible-valued IRC hospital, the attainable stable sets are the
meet-closed subfamilies of the original stable set containing the favourite. -/
theorem singleHospital_attainable_stable_sets_iff
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y))
    (hFeas : ∀ Y, Set.InjOn seller (C Y))
    (hRSub : R.Substitutable) (hRIRC : R.Consistent) (hCIRC : C.Consistent)
    (T : Set (ContractAssignment seller (R (Set.range seller)))) :
    (∃ D : ChoiceFunction X, C.IsCompletionOf seller D ∧ D.Substitutable ∧ D.Consistent ∧
      {A | (singleHospitalMarket seller D).Stable A} = ContractAssignment.terms '' T) ↔
    (∀ A ∈ T, (singleHospitalMarket seller C).Stable A.terms) ∧
      ContractAssignment.favourite (R.choose_subset (Set.range seller)) ∈ T ∧ InfClosed T :=
  singleHospital_attainable_stable_sets_iff_of_feasible_new hHiring hRSub hRIRC hCIRC T
    (fun _ _ ↦ (hFeas _).mono Set.sdiff_subset)

omit [Finite X] in
/-- The original stable set is exactly attainable when its assignments pass
the interval test and have cutoffs. Every favourite, if it exists, is already
stable under the original hospital. -/
theorem singleHospital_exact_whole_stable_set_iff_hasLeastAvailable
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y))
    (hRSub : R.Substitutable) (hRIRC : R.Consistent) :
    (∃ D : ChoiceFunction X, C.IsCompletionOf seller D ∧ D.Substitutable ∧ D.Consistent ∧
      {A | (singleHospitalMarket seller D).Stable A} =
        {A | (singleHospitalMarket seller C).Stable A}) ↔
    (∀ A : ContractAssignment seller (R (Set.range seller)),
      (singleHospitalMarket seller C).Stable A.terms → A.FixedOnImprovementInterval C) ∧
    ContractAssignment.HasLeastAvailable {A : ContractAssignment seller (R (Set.range seller)) |
      (singleHospitalMarket seller C).Stable A.terms} := by
  let T := {A : ContractAssignment seller (R (Set.range seller)) |
    (singleHospitalMarket seller C).Stable A.terms}
  have hOriginal : {A | (singleHospitalMarket seller C).Stable A} =
      ContractAssignment.terms '' T := by
    apply Set.Subset.antisymm
    · intro A hA
      obtain ⟨B, hBA⟩ :=
        exists_contractAssignment_of_stable seller hHiring hRIRC
          (ChoiceFunction.isCompletionOf_refl seller C) hA
      have hB : B ∈ T := by
        change (singleHospitalMarket seller C).Stable B.terms
        rwa [hBA]
      exact ⟨B, hB, hBA⟩
    · rintro _ ⟨A, hA, rfl⟩
      exact hA
  rw [hOriginal, singleHospital_attainable_stable_sets_iff_hasLeastAvailable hHiring hRSub hRIRC T]
  refine ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, ?_, h.2⟩⟩
  intro A hA
  exact (singleHospitalMarket_stable_under_all_completions_iff seller hHiring hRIRC).mpr
    ⟨A, rfl, hA⟩ C (ChoiceFunction.isCompletionOf_refl seller C)

/-- Exact realization of the whole stable set requires two things. Every
originally stable assignment must be kept throughout its improvement interval,
and the stable assignments must be closed under meets. The favourite is
automatically stable, even without hospital IRC or feasibility. -/
theorem singleHospital_exact_whole_stable_set_iff_fixedOnImprovementInterval
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y))
    (hRSub : R.Substitutable) (hRIRC : R.Consistent) :
    (∃ D : ChoiceFunction X, C.IsCompletionOf seller D ∧ D.Substitutable ∧ D.Consistent ∧
      {A | (singleHospitalMarket seller D).Stable A} =
        {A | (singleHospitalMarket seller C).Stable A}) ↔
    (∀ A : ContractAssignment seller (R (Set.range seller)),
      (singleHospitalMarket seller C).Stable A.terms → A.FixedOnImprovementInterval C) ∧
    InfClosed {A : ContractAssignment seller (R (Set.range seller)) |
      (singleHospitalMarket seller C).Stable A.terms} := by
  rw [singleHospital_exact_whole_stable_set_iff_hasLeastAvailable hHiring hRSub hRIRC,
    ContractAssignment.hasLeastAvailable_iff_infClosed]

/-- For an IRC hospital, suppose the newly chosen terms on each original
stable assignment's improvement menu are feasible. Then meet closure is
the only remaining condition for exact realization. -/
theorem singleHospital_exact_whole_stable_set_iff_of_feasible_new
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y))
    (hFeas : ∀ A : ContractAssignment seller (R (Set.range seller)),
      (singleHospitalMarket seller C).Stable A.terms →
        Set.InjOn seller (C A.improvementMenu \ A.terms))
    (hRSub : R.Substitutable) (hRIRC : R.Consistent) (hCIRC : C.Consistent) :
    (∃ D : ChoiceFunction X, C.IsCompletionOf seller D ∧ D.Substitutable ∧ D.Consistent ∧
      {A | (singleHospitalMarket seller D).Stable A} =
        {A | (singleHospitalMarket seller C).Stable A}) ↔
    InfClosed {A : ContractAssignment seller (R (Set.range seller)) |
      (singleHospitalMarket seller C).Stable A.terms} := by
  rw [singleHospital_exact_whole_stable_set_iff_fixedOnImprovementInterval hHiring hRSub hRIRC]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  intro A hA
  exact (ContractAssignment.fixedOnImprovementInterval_iff hCIRC).mpr
    ((singleHospitalMarket_stable_terms_iff_of_feasible_new seller hCIRC A (hFeas A hA)).mp hA)

/-- Specialization of `singleHospital_exact_whole_stable_set_iff_of_feasible_new` to an IRC
hospital with feasible choices on all menus. -/
theorem singleHospital_exact_whole_stable_set_iff
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y))
    (hFeas : ∀ Y, Set.InjOn seller (C Y))
    (hRSub : R.Substitutable) (hRIRC : R.Consistent) (hCIRC : C.Consistent) :
    (∃ D : ChoiceFunction X, C.IsCompletionOf seller D ∧ D.Substitutable ∧ D.Consistent ∧
      {A | (singleHospitalMarket seller D).Stable A} =
        {A | (singleHospitalMarket seller C).Stable A}) ↔
    InfClosed {A : ContractAssignment seller (R (Set.range seller)) |
      (singleHospitalMarket seller C).Stable A.terms} :=
  singleHospital_exact_whole_stable_set_iff_of_feasible_new hHiring
    (fun _ _ ↦ (hFeas _).mono Set.sdiff_subset) hRSub hRIRC hCIRC

omit [Finite X] in
/-- With IRC on covering menus, if one substitutable completion preserves every
original stable outcome, some substitutable IRC completion has exactly the
original stable set. The preserving rule itself need not satisfy IRC, and
the original hospital may choose several terms of one doctor. This holds
even for infinite contract types. -/
theorem singleHospital_preserves_whole_stable_set_iff_exact
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y))
    (hRSub : R.Substitutable) (hRIRC : R.Consistent) (hIRC :
      C.ConsistentOn (Covers seller (R (Set.range seller)))) :
    (∃ D : ChoiceFunction X, C.IsCompletionOf seller D ∧ D.Substitutable ∧
      ∀ A, (singleHospitalMarket seller C).Stable A → (singleHospitalMarket seller D).Stable A) ↔
    (∃ D : ChoiceFunction X, C.IsCompletionOf seller D ∧ D.Substitutable ∧ D.Consistent ∧
      {A | (singleHospitalMarket seller D).Stable A} =
        {A | (singleHospitalMarket seller C).Stable A}) := by
  constructor
  · rintro ⟨D, hComp, hDSub, hPres⟩
    apply (singleHospital_exact_whole_stable_set_iff_hasLeastAvailable hHiring hRSub hRIRC).mpr
    refine ⟨fun A hA ↦ singleHospitalMarket_fixedOnImprovementInterval_of_stable_completion
      hHiring hComp hDSub (hPres A.terms hA), ?_⟩
    apply hasLeastAvailable_of_stable hHiring hComp hDSub (fun A hA ↦ hPres A.terms hA)
    intro K hD
    have hChoice : Set.InjOn seller (D K.improvementMenu) := hD ▸ K.injOn_terms
    have hC := (hComp.eq_of_injOn hChoice).symm.trans hD
    apply singleHospitalMarket_stable_of_fixedOnImprovementInterval seller (A := K)
    intro Y hKY hY
    have hFull : Covers seller (R (Set.range seller)) Y :=
      K.image_terms.ge.trans (Set.image_mono hKY)
    exact (hIRC hFull (hFull.mono hY) (hC.le.trans hKY) hY).trans hC
  · rintro ⟨D, hComp, hDSub, _, hEq⟩
    refine ⟨D, hComp, hDSub, fun A hA ↦ ?_⟩
    have hMem : A ∈ {Y | (singleHospitalMarket seller C).Stable Y} := hA
    rwa [← hEq] at hMem

/-- When newly chosen terms are feasible at each stable assignment and the
hospital satisfies IRC, preservation is equivalent to meet closure. -/
theorem singleHospital_preserves_whole_stable_set_iff_of_feasible_new
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y))
    (hFeas : ∀ A : ContractAssignment seller (R (Set.range seller)),
      (singleHospitalMarket seller C).Stable A.terms →
        Set.InjOn seller (C A.improvementMenu \ A.terms))
    (hRSub : R.Substitutable) (hRIRC : R.Consistent) (hCIRC : C.Consistent) :
    (∃ D : ChoiceFunction X, C.IsCompletionOf seller D ∧ D.Substitutable ∧
      ∀ A, (singleHospitalMarket seller C).Stable A → (singleHospitalMarket seller D).Stable A) ↔
    InfClosed {A : ContractAssignment seller (R (Set.range seller)) |
      (singleHospitalMarket seller C).Stable A.terms} :=
  (singleHospital_preserves_whole_stable_set_iff_exact hHiring hRSub hRIRC
    (hCIRC.onDomain _)).trans
      (singleHospital_exact_whole_stable_set_iff_of_feasible_new hHiring hFeas hRSub hRIRC hCIRC)

/-- Specialization of `singleHospital_preserves_whole_stable_set_iff_of_feasible_new` to an IRC
hospital with feasible choices on all menus. -/
theorem singleHospital_preserves_whole_stable_set_iff
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y))
    (hFeas : ∀ Y, Set.InjOn seller (C Y))
    (hRSub : R.Substitutable) (hRIRC : R.Consistent) (hCIRC : C.Consistent) :
    (∃ D : ChoiceFunction X, C.IsCompletionOf seller D ∧ D.Substitutable ∧
      ∀ A, (singleHospitalMarket seller C).Stable A → (singleHospitalMarket seller D).Stable A) ↔
    InfClosed {A : ContractAssignment seller (R (Set.range seller)) |
      (singleHospitalMarket seller C).Stable A.terms} :=
  singleHospital_preserves_whole_stable_set_iff_of_feasible_new hHiring
    (fun _ _ ↦ (hFeas _).mono Set.sdiff_subset) hRSub hRIRC hCIRC

end MathEconLib.Matching
