/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Matching.Contracts.RosterCompletion
public import MathEconLib.Matching.Contracts.RosterStability

/-!
# Stable sets attainable under a term-independent roster rule

Assume finitely many contracts and strict doctor rankings with every own
term above unemployment. The hospital hires by applying a substitutable IRC
staffing rule `R` to the represented doctors. The chosen terms may depend
on the entire menu. Every stable outcome employs exactly `R (Set.range seller)`.

A family of assignments on that roster is the whole stable set of a
substitutable IRC completion exactly when it contains the doctor-favourite
assignment, is closed under doctorwise meets, and the original hospital
keeps each member whenever any subset of its improving offers is added.
The original hospital need satisfy neither IRC nor feasibility.

With full-menu IRC, if some substitutable completion preserves every
original stable outcome, a substitutable IRC completion realizes the
original stable set exactly. There is no feasibility hypothesis. Under
global hospital IRC, if the new contracts chosen from each stable assignment's
improvement menu are feasible, meet closure alone characterizes preservation.

The roster stable-set characterization in this module was developed for
an in-preparation writeup on substitute completions and stable outcomes.
-/

@[expose] public section

namespace MathEconLib.Matching

open MathEconLib.Choice

variable {X S : Type*} {seller : X → S}
  [∀ i, LinearOrder {x : X // seller x = i}] [Finite X]
variable {R : ChoiceFunction S} {C D : ChoiceFunction X}

omit [Finite X] in
private theorem choose_improvementMenu_inf_of_stable
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hComp : C.IsCompletionOf seller D)
    (hDSub : D.Substitutable)
    {A B : RosterAssignment seller (R (Set.range seller))}
    (hA : (rosterMarket seller D).Stable A.terms)
    (hB : (rosterMarket seller D).Stable B.terms) :
    D (A ⊓ B).improvementMenu = (A ⊓ B).terms := by
  have hsub : D (A ⊓ B).improvementMenu ⊆ (A ⊓ B).terms := by
    intro x hx
    by_contra hn
    have hnew : x ∈ (A ⊓ B).improvementMenu \ (A ⊓ B).terms := ⟨D.choose_subset _ hx, hn⟩
    rw [RosterAssignment.improvementMenu_inf_sdiff_terms] at hnew
    have reject (P : RosterAssignment seller (R (Set.range seller)))
        (hP : (rosterMarket seller D).Stable P.terms) (hle : A ⊓ B ≤ P)
        (hp : x ∈ P.improvementMenu \ P.terms) : False :=
      hp.2 (rosterMarket_choice_inter_improvementMenu_subset seller hDSub hP
        (P.terms_subset_improvementMenu.trans (RosterAssignment.improvementMenu_antitone hle))
        ⟨hx, hp.1⟩)
    rcases hnew with hp | hp
    · exact reject A hA inf_le_left hp
    · exact reject B hB inf_le_right hp
  have hEq := hComp.eq_of_injOn ((A ⊓ B).injOn_terms.mono hsub)
  apply ((A ⊓ B).injOn_terms.image_eq_image_iff hsub Set.Subset.rfl).mp
  rw [hEq, hRoster, RosterAssignment.image_improvementMenu, RosterAssignment.image_terms]

omit [Finite X] in
/-- If a final-roster assignment is stable under a substitutable completion,
the original hospital must keep it throughout its improvement interval.
The largest menu represents every doctor with a contract, so staffing pins
down the choice there. Substitutability retains the incumbents on smaller
menus and stability rules out any extra terms. No IRC assumption is needed. -/
theorem rosterMarket_fixedOnImprovements_of_stable_completion
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hComp : C.IsCompletionOf seller D) (hDSub : D.Substitutable)
    {A : RosterAssignment seller (R (Set.range seller))}
    (hA : (rosterMarket seller D).Stable A.terms) :
    A.FixedOnImprovements C := by
  have hBig : D A.improvementMenu = A.terms := by
    simpa only [inf_idem] using choose_improvementMenu_inf_of_stable hRoster hComp hDSub hA hA
  intro Y hAY hY
  have hsub : D Y ⊆ A.terms := fun _ hx ↦
    rosterMarket_choice_inter_improvementMenu_subset seller hDSub hA hAY
      ⟨hx, hY (D.choose_subset _ hx)⟩
  rw [← hComp.eq_of_injOn (A.injOn_terms.mono hsub)]
  exact Set.Subset.antisymm hsub fun _ hx ↦ hDSub.mem_of_subset hY (hBig.symm ▸ hx) (hAY hx)

/-- Exact attainability for an arbitrary hospital with the given staffing rule.
A target family must contain the favourite and be closed under meets. The
hospital must choose each target on its entire improvement interval. These
conditions suffice even if the hospital violates IRC or chooses several terms
of one doctor. Equality of stable sets rules out additional stable outcomes. -/
theorem roster_attainable_stable_sets_iff_fixedOnImprovements
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hRSub : R.Substitutable) (hRIRC : R.Consistent)
    (T : Set (RosterAssignment seller (R (Set.range seller)))) :
    (∃ D : ChoiceFunction X, C.IsCompletionOf seller D ∧ D.Substitutable ∧ D.Consistent ∧
      {A | (rosterMarket seller D).Stable A} = RosterAssignment.terms '' T) ↔
    (∀ A ∈ T, A.FixedOnImprovements C) ∧
      RosterAssignment.favourite (R.choose_subset (Set.range seller)) ∈ T ∧ InfClosed T := by
  constructor
  · rintro ⟨D, hComp, hDSub, hDIRC, hEq⟩
    have stable_of_mem {A : RosterAssignment seller (R (Set.range seller))}
        (hA : A ∈ T) : (rosterMarket seller D).Stable A.terms := by
      have hmem : A.terms ∈ RosterAssignment.terms '' T := ⟨A, hA, rfl⟩
      rwa [← hEq] at hmem
    have mem_of_stable {A : RosterAssignment seller (R (Set.range seller))}
        (hA : (rosterMarket seller D).Stable A.terms) : A ∈ T := by
      have hmem : A.terms ∈ {Y | (rosterMarket seller D).Stable Y} := hA
      rw [hEq] at hmem
      obtain ⟨B, hB, hBA⟩ := hmem
      exact RosterAssignment.terms_injective hBA ▸ hB
    refine ⟨?_, mem_of_stable
      (rosterMarket_favourite_stable seller hRoster hRIRC hComp), ?_⟩
    · exact fun _ hA ↦ rosterMarket_fixedOnImprovements_of_stable_completion
        hRoster hComp hDSub (stable_of_mem hA)
    · intro A hA B hB
      apply mem_of_stable
      apply (rosterMarket_stable_terms_iff_of_substitutable seller hDSub hDIRC _).mpr
      exact choose_improvementMenu_inf_of_stable hRoster hComp hDSub
        (stable_of_mem hA) (stable_of_mem hB)
  · rintro ⟨hStable, hTop, hT⟩
    let D := rosterCompletion seller R T
    have hDSub : D.Substitutable := rosterCompletion_substitutable hRSub
    have hDIRC : D.Consistent := rosterCompletion_consistent hRIRC hT
    have hComp : C.IsCompletionOf seller D :=
      rosterCompletion_isCompletionOf_of_fixedOnImprovements hRIRC hRoster hT hStable
    refine ⟨D, hComp, hDSub, hDIRC, Set.Subset.antisymm ?_ ?_⟩
    · intro Y hY
      obtain ⟨A, rfl⟩ :=
        exists_rosterAssignment_of_stable seller hRoster hRIRC hComp hY
      have hEq := (rosterMarket_stable_terms_iff_of_substitutable seller hDSub hDIRC A).mp hY
      have hTopMenu : (RosterAssignment.favourite
          (R.choose_subset (Set.range seller))).terms ⊆ A.improvementMenu :=
        RosterAssignment.terms_subset_improvementMenu_iff.mpr
          (RosterAssignment.le_favourite _ A)
      obtain ⟨K, hK, hKY, hbound⟩ :=
        exists_rosterCompletion_cutoff hT ⟨_, hTop, hTopMenu⟩
      have hKA : K.terms ⊆ A.terms := by
        rw [← hEq]
        exact rosterCompletion_terms_subset hRIRC hKY hbound
      have hKeq : K.terms = A.terms :=
        (A.injOn_terms.image_eq_image_iff hKA Set.Subset.rfl).mp
          (K.image_terms.trans A.image_terms.symm)
      exact ⟨K, hK, hKeq⟩
    · rintro Y ⟨A, hA, rfl⟩
      apply (rosterMarket_stable_terms_iff_of_substitutable seller hDSub hDIRC A).mpr
      exact rosterCompletion_eq_terms_on_improvementMenu hRIRC hA

/-- With hospital IRC, original stability characterizes eligible targets if
the new contracts chosen on each target's improvement menu are feasible. -/
theorem roster_attainable_stable_sets_iff_of_feasible_new
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hRSub : R.Substitutable) (hRIRC : R.Consistent) (hCIRC : C.Consistent)
    (T : Set (RosterAssignment seller (R (Set.range seller))))
    (hFeas : ∀ A ∈ T, Set.InjOn seller (C A.improvementMenu \ A.terms)) :
    (∃ D : ChoiceFunction X, C.IsCompletionOf seller D ∧ D.Substitutable ∧ D.Consistent ∧
      {A | (rosterMarket seller D).Stable A} = RosterAssignment.terms '' T) ↔
    (∀ A ∈ T, (rosterMarket seller C).Stable A.terms) ∧
      RosterAssignment.favourite (R.choose_subset (Set.range seller)) ∈ T ∧ InfClosed T := by
  rw [roster_attainable_stable_sets_iff_fixedOnImprovements hRoster hRSub hRIRC T]
  refine and_congr ?_ Iff.rfl
  exact forall_congr' fun A ↦ forall_congr' fun hA ↦
    (RosterAssignment.fixedOnImprovements_iff hCIRC).trans
      (rosterMarket_stable_terms_iff_of_feasible_new seller hCIRC A (hFeas A hA)).symm

/-- For a feasible-valued IRC hospital, the attainable stable sets are the
meet-closed subfamilies of the original stable set containing the favourite. -/
theorem roster_attainable_stable_sets_iff
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hFeas : ∀ Y, Set.InjOn seller (C Y))
    (hRSub : R.Substitutable) (hRIRC : R.Consistent) (hCIRC : C.Consistent)
    (T : Set (RosterAssignment seller (R (Set.range seller)))) :
    (∃ D : ChoiceFunction X, C.IsCompletionOf seller D ∧ D.Substitutable ∧ D.Consistent ∧
      {A | (rosterMarket seller D).Stable A} = RosterAssignment.terms '' T) ↔
    (∀ A ∈ T, (rosterMarket seller C).Stable A.terms) ∧
      RosterAssignment.favourite (R.choose_subset (Set.range seller)) ∈ T ∧ InfClosed T :=
  roster_attainable_stable_sets_iff_of_feasible_new hRoster hRSub hRIRC hCIRC T
    (fun _ _ ↦ (hFeas _).mono Set.sdiff_subset)

/-- Exact realization of the whole stable set requires two things. Every
originally stable assignment must be kept throughout its improvement interval,
and the stable assignments must be closed under meets. The favourite is
automatically stable, even without hospital IRC or feasibility. -/
theorem roster_exact_whole_stable_set_iff_fixedOnImprovements
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hRSub : R.Substitutable) (hRIRC : R.Consistent) :
    (∃ D : ChoiceFunction X, C.IsCompletionOf seller D ∧ D.Substitutable ∧ D.Consistent ∧
      {A | (rosterMarket seller D).Stable A} = {A | (rosterMarket seller C).Stable A}) ↔
    (∀ A : RosterAssignment seller (R (Set.range seller)),
      (rosterMarket seller C).Stable A.terms → A.FixedOnImprovements C) ∧
    InfClosed {A : RosterAssignment seller (R (Set.range seller)) |
      (rosterMarket seller C).Stable A.terms} := by
  let T := {A : RosterAssignment seller (R (Set.range seller)) |
    (rosterMarket seller C).Stable A.terms}
  have hOriginal : {A | (rosterMarket seller C).Stable A} =
      RosterAssignment.terms '' T := by
    apply Set.Subset.antisymm
    · intro A hA
      obtain ⟨B, hBA⟩ :=
        exists_rosterAssignment_of_stable seller hRoster hRIRC
          (ChoiceFunction.isCompletionOf_refl seller C) hA
      have hB : B ∈ T := by
        change (rosterMarket seller C).Stable B.terms
        rwa [hBA]
      exact ⟨B, hB, hBA⟩
    · rintro _ ⟨A, hA, rfl⟩
      exact hA
  rw [hOriginal, roster_attainable_stable_sets_iff_fixedOnImprovements hRoster hRSub hRIRC T]
  exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1,
    rosterMarket_favourite_stable_original seller hRoster hRIRC, h.2⟩⟩

/-- For an IRC hospital, suppose the newly chosen terms on each original
stable assignment's improvement menu are feasible. Then meet closure is
the only remaining condition for exact realization. -/
theorem roster_exact_whole_stable_set_iff_of_feasible_new
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hFeas : ∀ A : RosterAssignment seller (R (Set.range seller)),
      (rosterMarket seller C).Stable A.terms → Set.InjOn seller (C A.improvementMenu \ A.terms))
    (hRSub : R.Substitutable) (hRIRC : R.Consistent) (hCIRC : C.Consistent) :
    (∃ D : ChoiceFunction X, C.IsCompletionOf seller D ∧ D.Substitutable ∧ D.Consistent ∧
      {A | (rosterMarket seller D).Stable A} = {A | (rosterMarket seller C).Stable A}) ↔
    InfClosed {A : RosterAssignment seller (R (Set.range seller)) |
      (rosterMarket seller C).Stable A.terms} := by
  rw [roster_exact_whole_stable_set_iff_fixedOnImprovements hRoster hRSub hRIRC]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  intro A hA
  exact (RosterAssignment.fixedOnImprovements_iff hCIRC).mpr
    ((rosterMarket_stable_terms_iff_of_feasible_new seller hCIRC A (hFeas A hA)).mp hA)

/-- Specialization of `roster_exact_whole_stable_set_iff_of_feasible_new` to an IRC
hospital with feasible choices on all menus. -/
theorem roster_exact_whole_stable_set_iff
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hFeas : ∀ Y, Set.InjOn seller (C Y))
    (hRSub : R.Substitutable) (hRIRC : R.Consistent) (hCIRC : C.Consistent) :
    (∃ D : ChoiceFunction X, C.IsCompletionOf seller D ∧ D.Substitutable ∧ D.Consistent ∧
      {A | (rosterMarket seller D).Stable A} = {A | (rosterMarket seller C).Stable A}) ↔
    InfClosed {A : RosterAssignment seller (R (Set.range seller)) |
      (rosterMarket seller C).Stable A.terms} :=
  roster_exact_whole_stable_set_iff_of_feasible_new hRoster
    (fun _ _ ↦ (hFeas _).mono Set.sdiff_subset) hRSub hRIRC hCIRC

/-- With full-menu IRC, if one substitutable completion preserves every
original stable outcome, some substitutable IRC completion has exactly the
original stable set. The preserving rule itself need not satisfy IRC, and
the original hospital may choose several terms of one doctor. -/
theorem roster_preserves_whole_stable_set_iff_exact
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hRSub : R.Substitutable) (hRIRC : R.Consistent) (hIRC : FullMenuIRC seller R C) :
    (∃ D : ChoiceFunction X, C.IsCompletionOf seller D ∧ D.Substitutable ∧
      ∀ A, (rosterMarket seller C).Stable A → (rosterMarket seller D).Stable A) ↔
    (∃ D : ChoiceFunction X, C.IsCompletionOf seller D ∧ D.Substitutable ∧ D.Consistent ∧
      {A | (rosterMarket seller D).Stable A} = {A | (rosterMarket seller C).Stable A}) := by
  constructor
  · rintro ⟨D, hComp, hDSub, hPres⟩
    apply (roster_exact_whole_stable_set_iff_fixedOnImprovements hRoster hRSub hRIRC).mpr
    refine ⟨fun A hA ↦ rosterMarket_fixedOnImprovements_of_stable_completion
      hRoster hComp hDSub (hPres A.terms hA), ?_⟩
    intro A hA B hB
    have hD := choose_improvementMenu_inf_of_stable hRoster hComp hDSub
      (hPres A.terms hA) (hPres B.terms hB)
    have hChoice : Set.InjOn seller (D (A ⊓ B).improvementMenu) := hD ▸ (A ⊓ B).injOn_terms
    have hC := (hComp.eq_of_injOn hChoice).symm.trans hD
    apply rosterMarket_stable_of_fixedOnImprovements seller (A := A ⊓ B)
    intro Y hMY hY
    have hFull : RepresentsFinalRoster seller R Y :=
      (A ⊓ B).image_terms.ge.trans (Set.image_mono hMY)
    exact (hIRC hFull (hC.le.trans hMY) hY).trans hC
  · rintro ⟨D, hComp, hDSub, _, hEq⟩
    refine ⟨D, hComp, hDSub, fun A hA ↦ ?_⟩
    have hMem : A ∈ {Y | (rosterMarket seller C).Stable Y} := hA
    rwa [← hEq] at hMem

/-- When newly chosen terms are feasible at each stable assignment and the
hospital satisfies IRC, preservation is equivalent to meet closure. -/
theorem roster_preserves_whole_stable_set_iff_of_feasible_new
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hFeas : ∀ A : RosterAssignment seller (R (Set.range seller)),
      (rosterMarket seller C).Stable A.terms → Set.InjOn seller (C A.improvementMenu \ A.terms))
    (hRSub : R.Substitutable) (hRIRC : R.Consistent) (hCIRC : C.Consistent) :
    (∃ D : ChoiceFunction X, C.IsCompletionOf seller D ∧ D.Substitutable ∧
      ∀ A, (rosterMarket seller C).Stable A → (rosterMarket seller D).Stable A) ↔
    InfClosed {A : RosterAssignment seller (R (Set.range seller)) |
      (rosterMarket seller C).Stable A.terms} :=
  (roster_preserves_whole_stable_set_iff_exact hRoster hRSub hRIRC
    (fullMenuIRC_of_consistent hCIRC)).trans
      (roster_exact_whole_stable_set_iff_of_feasible_new hRoster hFeas hRSub hRIRC hCIRC)

/-- Specialization of `roster_preserves_whole_stable_set_iff_of_feasible_new` to an IRC
hospital with feasible choices on all menus. -/
theorem roster_preserves_whole_stable_set_iff
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hFeas : ∀ Y, Set.InjOn seller (C Y))
    (hRSub : R.Substitutable) (hRIRC : R.Consistent) (hCIRC : C.Consistent) :
    (∃ D : ChoiceFunction X, C.IsCompletionOf seller D ∧ D.Substitutable ∧
      ∀ A, (rosterMarket seller C).Stable A → (rosterMarket seller D).Stable A) ↔
    InfClosed {A : RosterAssignment seller (R (Set.range seller)) |
      (rosterMarket seller C).Stable A.terms} :=
  roster_preserves_whole_stable_set_iff_of_feasible_new hRoster
    (fun _ _ ↦ (hFeas _).mono Set.sdiff_subset) hRSub hRIRC hCIRC

end MathEconLib.Matching
