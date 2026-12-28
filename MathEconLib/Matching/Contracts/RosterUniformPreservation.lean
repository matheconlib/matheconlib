/-
Copyright (c) 2026 Scott Duke Kominers, MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers, MathEconLib contributors
-/
module

public import MathEconLib.Matching.Contracts.RosterStableSets

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Prod.Lex.Basic

/-!
# Uniform preservation under term-independent staffing

In a one-hospital market, the staffing rule `R` selects doctors independently of contract
terms. The hospital rule `C` chooses one term per selected doctor. Each doctor strictly
ranks their own terms and prefers each to unemployment. The final roster consists of
the doctors hired when all contracts are available. A menu is full if it offers at least
one term to each doctor on the final roster.

Suppose the contract set is finite, both rules satisfy irrelevance of rejected contracts
(IRC), and the staffing rule is substitutable. The following conditions are equivalent.

* A term chosen from a full menu remains chosen on any smaller full menu containing it.
* On full menus, each hired doctor's selected term depends only on that doctor's offers.
* For each profile of doctor rankings, a substitutable completion preserves every original
  stable assignment. It can depend on the profile and need not satisfy IRC.
* A single substitutable IRC completion gives exactly the original stable set at every profile.

A completion can differ from `C` only by taking several terms of some doctor. Substitutable
completions cannot add stable assignments, even without IRC. Thus the one-way requirement
in the third condition already gives equality at that profile.

`uniformRosterCompletion` keeps the original choice on full menus. Elsewhere it takes all
offered terms of each hired doctor. Each stable assignment employs the final roster, so
every menu used to test a deviation from that assignment is full.

`preservesRosterStability_iff_agree_on_full` shows that a fixed substitutable completion
preserves all stable assignments at every profile exactly when it agrees on full menus.
Equivalently, it lies below `uniformRosterCompletion` in the pointwise order on choices.
Under full-roster contraction, `isGreatest_uniformRosterCompletion` makes this construction
the greatest such completion, including among competitors that need not satisfy IRC.

`profilewise_preservation_iff_uniform_preservation` compares the two quantifier orders.
The key step, `fullRosterContraction_of_profilewise_preservation`, tests the union of two
assignments made stable by the same profile. This implication needs no substitutability
of the staffing rule and no IRC of the completion.

The fixed-profile stable-set result is in `RosterStableSets`. These results are part of
ongoing work on substitute completions and stable outcomes. The characterization with
explicit agreement on full menus was suggested by Svyable in the review of PR #358.
-/

@[expose] public section

namespace MathEconLib.Matching

open MathEconLib.Choice

variable {X S : Type*} {seller : X → S} {R : ChoiceFunction S} {C : ChoiceFunction X}

/-- A menu represents the final roster if it offers a contract of each doctor
selected when every doctor is represented. -/
def RepresentsFinalRoster (seller : X → S) (R : ChoiceFunction S) (Y : Set X) : Prop :=
  R (Set.range seller) ⊆ seller '' Y

/-- The Chernoff contraction condition on menus representing the final roster. -/
def FullRosterContraction (seller : X → S) (R : ChoiceFunction S)
    (C : ChoiceFunction X) : Prop :=
  ∀ ⦃U V : Set X⦄, U ⊆ V → RepresentsFinalRoster seller R U → C V ∩ U ⊆ C U

theorem RepresentsFinalRoster.mono {U V : Set X} (h : RepresentsFinalRoster seller R U)
    (hUV : U ⊆ V) : RepresentsFinalRoster seller R V :=
  h.trans (Set.image_mono hUV)

theorem RepresentsFinalRoster.roster_eq {Y : Set X}
    (hY : RepresentsFinalRoster seller R Y) (hRIRC : R.Consistent) :
    R (seller '' Y) = R (Set.range seller) :=
  hRIRC hY (Set.image_subset_range seller Y)

/-- On menus representing the final roster, a selected doctor's chosen term
depends only on the terms offered by that doctor. -/
def OwnTermsDetermineChoice (seller : X → S) (R : ChoiceFunction S)
    (C : ChoiceFunction X) : Prop :=
  ∀ ⦃U V : Set X⦄, RepresentsFinalRoster seller R U → RepresentsFinalRoster seller R V →
    ∀ ⦃x y : X⦄, x ∈ C U → y ∈ C V → seller x = seller y →
      {z ∈ U | seller z = seller x} = {z ∈ V | seller z = seller x} → x = y

/-- Full-roster contraction is equivalent to independence of other doctors' offers on
full menus. No substitutability assumption on the staffing rule is needed here. -/
theorem fullRosterContraction_iff_ownTermsDetermineChoice
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hFeas : ∀ Y, Set.InjOn seller (C Y))
    (hRIRC : R.Consistent) (hCIRC : C.Consistent) :
    FullRosterContraction seller R C ↔ OwnTermsDetermineChoice seller R C := by
  classical
  have hImage {Y : Set X} (hY : RepresentsFinalRoster seller R Y) :
      seller '' C Y = R (Set.range seller) := (hRoster Y).trans (hY.roster_eq hRIRC)
  constructor
  · intro h U V hU hV x y hx hy hxy hOwn
    have hUnion := hU.mono (Set.subset_union_left (s := U) (t := V))
    have hxW : seller x ∈ R (Set.range seller) :=
      hImage hU ▸ Set.mem_image_of_mem seller hx
    have hxUnion : seller x ∈ seller '' C (U ∪ V) := (hImage hUnion).symm ▸ hxW
    obtain ⟨z, hz, hzx⟩ := hxUnion
    have hzMem := C.choose_subset _ hz
    have hzBoth : z ∈ U ∩ V := by
      rcases hzMem with hzU | hzV
      · have hzu : z ∈ {z ∈ U | seller z = seller x} := ⟨hzU, hzx⟩
        have hzv : z ∈ {z ∈ V | seller z = seller x} := hOwn ▸ hzu
        exact ⟨hzU, hzv.1⟩
      · have hzv : z ∈ {z ∈ V | seller z = seller x} := ⟨hzV, hzx⟩
        have hzu : z ∈ {z ∈ U | seller z = seller x} := hOwn.symm ▸ hzv
        exact ⟨hzu.1, hzV⟩
    have hzU := h Set.subset_union_left hU ⟨hz, hzBoth.1⟩
    have hzV := h Set.subset_union_right hV ⟨hz, hzBoth.2⟩
    exact (hFeas U hzU hx hzx).symm.trans (hFeas V hzV hy (hzx.trans hxy))
  · intro h U V hUV hU x hx
    have hV := hU.mono hUV
    have hxW : seller x ∈ R (Set.range seller) :=
      hImage hV ▸ Set.mem_image_of_mem seller hx.1
    have hxU : seller x ∈ seller '' C U := (hImage hU).symm ▸ hxW
    obtain ⟨y, hy, hyx⟩ := hxU
    let U' := insert x (C U)
    let V' := insert y (C V)
    have hU' : RepresentsFinalRoster seller R U' := by
      change R (Set.range seller) ⊆ seller '' U'
      rw [← hImage hU]
      exact Set.image_mono (Set.subset_insert x (C U))
    have hV' : RepresentsFinalRoster seller R V' := by
      change R (Set.range seller) ⊆ seller '' V'
      rw [← hImage hV]
      exact Set.image_mono (Set.subset_insert y (C V))
    have hCU' : C U' = C U :=
      hCIRC (Set.subset_insert x (C U)) (Set.insert_subset_iff.mpr ⟨hx.2, C.choose_subset _⟩)
    have hCV' : C V' = C V :=
      hCIRC (Set.subset_insert y (C V))
        (Set.insert_subset_iff.mpr ⟨hUV (C.choose_subset _ hy), C.choose_subset _⟩)
    have hOwn : {z ∈ U' | seller z = seller y} = {z ∈ V' | seller z = seller y} := by
      ext z
      constructor
      · intro hz
        refine ⟨?_, hz.2⟩
        rcases Set.mem_insert_iff.mp hz.1 with rfl | hzU
        · exact Set.mem_insert_of_mem _ hx.1
        · rw [hFeas U hzU hy hz.2]
          exact Set.mem_insert _ _
      · intro hz
        refine ⟨?_, hz.2⟩
        rcases Set.mem_insert_iff.mp hz.1 with rfl | hzV
        · exact Set.mem_insert_of_mem _ hy
        · rw [hFeas V hzV hx.1 (hz.2.trans hyx)]
          exact Set.mem_insert _ _
    have hy' : y ∈ C U' := hCU'.symm ▸ hy
    have hx' : x ∈ C V' := hCV'.symm ▸ hx.1
    exact h hU' hV' hy' hx' hyx hOwn ▸ hy

/-- Keep the original choice on full menus. On any other menu keep all offered terms
of each doctor selected by the staffing rule. -/
noncomputable def uniformRosterCompletion (seller : X → S) (R : ChoiceFunction S)
    (C : ChoiceFunction X) : ChoiceFunction X := by
  classical
  refine ⟨fun Y ↦ if RepresentsFinalRoster seller R Y then C Y
    else {x ∈ Y | seller x ∈ R (seller '' Y)}, ?_⟩
  intro Y
  split
  · exact C.choose_subset _
  · exact fun _ hx ↦ hx.1

theorem uniformRosterCompletion_eq_of_full {Y : Set X}
    (hY : RepresentsFinalRoster seller R Y) : uniformRosterCompletion seller R C Y = C Y := by
  classical
  exact ite_eq_left hY

/-- On a menu missing a final-roster doctor, keep every offer of each selected doctor. -/
theorem uniformRosterCompletion_eq_of_partial {Y : Set X}
    (hY : ¬RepresentsFinalRoster seller R Y) :
    uniformRosterCompletion seller R C Y = {x ∈ Y | seller x ∈ R (seller '' Y)} := by
  classical
  exact ite_eq_right hY

/-- Completion may add terms but never changes the set of doctors hired. -/
theorem image_uniformRosterCompletion
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y)) (Y : Set X) :
    seller '' uniformRosterCompletion seller R C Y = R (seller '' Y) := by
  classical
  by_cases hY : RepresentsFinalRoster seller R Y
  · rw [uniformRosterCompletion_eq_of_full hY, hRoster]
  · rw [uniformRosterCompletion_eq_of_partial hY]
    ext i
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx.2
    · intro hi
      obtain ⟨x, hx, rfl⟩ := R.choose_subset _ hi
      exact ⟨x, ⟨hx, hi⟩, rfl⟩

/-- Any change adds another term for a doctor whose original term is retained. -/
theorem uniformRosterCompletion_isCompletionOf
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y)) :
    C.IsCompletionOf seller (uniformRosterCompletion seller R C) := by
  apply ChoiceFunction.isCompletionOf_of_le_of_image_subset
  · intro Y
    classical
    by_cases hY : RepresentsFinalRoster seller R Y
    · rw [uniformRosterCompletion_eq_of_full hY]
    · rw [uniformRosterCompletion_eq_of_partial hY]
      intro x hx
      refine ⟨C.choose_subset _ hx, ?_⟩
      rw [← hRoster]
      exact ⟨x, hx, rfl⟩
  · intro Y
    rw [image_uniformRosterCompletion hRoster, hRoster]

/-- For contractions to a menu missing a roster doctor, only staffing matters.
For contractions to a full menu, use full-roster contraction of the original rule. -/
theorem uniformRosterCompletion_substitutable
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y)) (hRSub : R.Substitutable)
    (hFull : FullRosterContraction seller R C) :
    (uniformRosterCompletion seller R C).Substitutable := by
  apply ChoiceFunction.substitutable_iff_chernoff.mpr
  intro U V hUV x hx
  classical
  by_cases hU : RepresentsFinalRoster seller R U
  · have hV := hU.mono hUV
    rw [uniformRosterCompletion_eq_of_full hU]
    apply hFull hUV hU
    rwa [uniformRosterCompletion_eq_of_full hV] at hx
  · rw [uniformRosterCompletion_eq_of_partial hU]
    refine ⟨hx.2, hRSub.mem_of_subset (Set.image_mono hUV) ?_ ⟨x, hx.2, rfl⟩⟩
    rw [← image_uniformRosterCompletion hRoster V]
    exact ⟨x, hx.1, rfl⟩

/-- Deleting rejected terms preserves the hired doctors and cannot move the menu
from one branch of the construction to the other. -/
theorem uniformRosterCompletion_consistent
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y)) (hRIRC : R.Consistent)
    (hCIRC : C.Consistent) : (uniformRosterCompletion seller R C).Consistent := by
  intro V U hDU hUV
  classical
  have hImg := Set.image_mono (f := seller) hDU
  rw [image_uniformRosterCompletion hRoster] at hImg
  by_cases hV : RepresentsFinalRoster seller R V
  · have hR : R (seller '' V) = R (Set.range seller) :=
      hRIRC hV (Set.image_subset_range seller V)
    have hU : RepresentsFinalRoster seller R U := by
      change R (Set.range seller) ⊆ seller '' U
      exact hR ▸ hImg
    rw [uniformRosterCompletion_eq_of_full hU, uniformRosterCompletion_eq_of_full hV]
    rw [uniformRosterCompletion_eq_of_full hV] at hDU
    exact hCIRC hDU hUV
  · have hU : ¬RepresentsFinalRoster seller R U := fun h ↦ hV (h.mono hUV)
    have hR := hRIRC hImg (Set.image_mono hUV)
    rw [uniformRosterCompletion_eq_of_partial hU, uniformRosterCompletion_eq_of_partial hV]
    rw [uniformRosterCompletion_eq_of_partial hV] at hDU
    apply Set.Subset.antisymm
    · intro x hx
      exact ⟨hUV hx.1, hR ▸ hx.2⟩
    · intro x hx
      exact ⟨hDU hx, hR.symm ▸ hx.2⟩

/-- A substitutable completion cannot create stable assignments. This specialization of
market-level transfer needs neither staffing assumptions, IRC, nor finiteness. -/
theorem rosterMarket_stable_of_substitutable_completion {D : ChoiceFunction X}
    [∀ i, LinearOrder {x : X // seller x = i}]
    (hComp : C.IsCompletionOf seller D) (hD : D.Substitutable)
    {A : Set X} (hA : (rosterMarket seller D).Stable A) : (rosterMarket seller C).Stable A := by
  let M := rosterMarket seller C
  have hS : ∀ i, (M.choiceS i).Substitutable := by
    intro i
    apply ChoiceFunction.substitutable_iff_chernoff.mpr
    intro U V hUV x hx
    obtain ⟨_, hi, hmax⟩ := (mem_rosterMarket_choiceS_iff seller C).mp hx.1
    exact (mem_rosterMarket_choiceS_iff seller C).mpr
      ⟨hx.2, hi, fun y hy hiy ↦ hmax y (hUV hy) hiy⟩
  exact M.stable_of_withBuyerCompletions_of_sellers_substitutable (fun _ ↦ D)
    (fun _ ↦ hComp) (fun _ ↦ hD) (rosterMarket_sellersUnitDemand seller C) hS hA

/-- Full-roster contraction suffices for exact stability preservation, for any
strict doctor orders. The choice `uniformRosterCompletion` is profile-independent. -/
theorem rosterMarket_stable_uniformRosterCompletion_iff
    [Finite X] [∀ i, LinearOrder {x : X // seller x = i}]
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hFeas : ∀ Y, Set.InjOn seller (C Y))
    (hRSub : R.Substitutable) (hRIRC : R.Consistent) (hCIRC : C.Consistent)
    (hFull : FullRosterContraction seller R C) {Y : Set X} :
    (rosterMarket seller (uniformRosterCompletion seller R C)).Stable Y ↔
      (rosterMarket seller C).Stable Y := by
  have hComp := uniformRosterCompletion_isCompletionOf hRoster
  have hSub := uniformRosterCompletion_substitutable hRoster hRSub hFull
  have hIRC := uniformRosterCompletion_consistent hRoster hRIRC hCIRC
  have hiff (A : RosterAssignment seller (R (Set.range seller))) :
      (rosterMarket seller (uniformRosterCompletion seller R C)).Stable A.terms ↔
        (rosterMarket seller C).Stable A.terms := by
    have hMenu : RepresentsFinalRoster seller R A.improvementMenu := by
      change R (Set.range seller) ⊆ seller '' A.improvementMenu
      rw (occs := .pos [1]) [← A.image_terms]
      exact Set.image_mono A.terms_subset_improvementMenu
    rw [rosterMarket_stable_terms_iff_of_substitutable seller hSub hIRC,
      rosterMarket_stable_terms_iff seller hFeas hCIRC, uniformRosterCompletion_eq_of_full hMenu]
  constructor
  · intro h
    obtain ⟨A, rfl⟩ := exists_rosterAssignment_of_stable seller hRoster hRSub hRIRC hComp h
    exact (hiff A).mp h
  · intro h
    obtain ⟨A, rfl⟩ := exists_rosterAssignment_of_stable seller hRoster hRSub hRIRC
      (ChoiceFunction.isCompletionOf_refl seller C) h
    exact (hiff A).mpr h

/-- A full-roster-agreeing substitutable choice forces the full-menu contraction
condition. No order on doctors' terms enters this implication. -/
theorem fullRosterContraction_of_agreeing_substitutable {D : ChoiceFunction X}
    (hD : D.Substitutable)
    (hAgree : ∀ Y, RepresentsFinalRoster seller R Y → D Y = C Y) :
    FullRosterContraction seller R C := by
  intro U V hUV hU
  rw [← hAgree U hU, ← hAgree V (hU.mono hUV)]
  exact (ChoiceFunction.substitutable_iff_chernoff.mp hD) hUV

/-- Under full-roster contraction, one substitutable IRC completion preserves
exactly the original stable set for all strict all-acceptable doctor orders. -/
theorem exists_uniform_completion_of_fullRosterContraction [Finite X]
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hFeas : ∀ Y, Set.InjOn seller (C Y))
    (hRSub : R.Substitutable) (hRIRC : R.Consistent) (hCIRC : C.Consistent)
    (hFull : FullRosterContraction seller R C) :
    ∃ D : ChoiceFunction X, C.IsCompletionOf seller D ∧ D.Substitutable ∧ D.Consistent ∧
      ∀ p : ∀ i, LinearOrder {x : X // seller x = i}, letI := p
        ∀ Y : Set X, (rosterMarket seller C).Stable Y ↔ (rosterMarket seller D).Stable Y := by
  refine ⟨uniformRosterCompletion seller R C, uniformRosterCompletion_isCompletionOf hRoster,
    uniformRosterCompletion_substitutable hRoster hRSub hFull,
    uniformRosterCompletion_consistent hRoster hRIRC hCIRC, ?_⟩
  intro p
  let _ := p
  intro Y
  exact (rosterMarket_stable_uniformRosterCompletion_iff
    hRoster hFeas hRSub hRIRC hCIRC hFull (Y := Y)).symm

/-- With agreement on full menus required explicitly, the extension problem is entirely
choice-theoretic. It needs neither finite menus nor feasibility nor IRC. -/
theorem fullRosterContraction_iff_exists_agreeing_completion
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y)) (hRSub : R.Substitutable) :
    FullRosterContraction seller R C ↔
      ∃ D : ChoiceFunction X, C.IsCompletionOf seller D ∧ D.Substitutable ∧
        ∀ Y, RepresentsFinalRoster seller R Y → D Y = C Y := by
  constructor
  · intro h
    exact ⟨_, uniformRosterCompletion_isCompletionOf hRoster,
      uniformRosterCompletion_substitutable hRoster hRSub h,
      fun _ hY ↦ uniformRosterCompletion_eq_of_full hY⟩
  · rintro ⟨D, -, hD, hAgree⟩
    exact fullRosterContraction_of_agreeing_substitutable hD hAgree

/-! ## Necessity from stable outcomes alone

Fix full menus `U ⊆ V` and a term `x ∈ C V ∩ U`. Rank `x` first, then the rest of `U`, then
the rest of `V`, then everything else. Restrict this order to each doctor's terms. Both
`C U` and `C V` are stable. A substitutable completion preserving them must choose a feasible
set on their union, since a better term chosen there would block the assignment giving its
doctor the worse term. It must therefore agree with the original choice on that union.
-/

/-- Break ties within each of the four groups by an arbitrary enumeration. -/
private theorem exists_nested_menu_order [Finite X] {U V : Set X} (hUV : U ⊆ V)
    {x : X} (hx : x ∈ U) :
    ∃ o : LinearOrder X, letI := o
      (∀ a ∈ U, ∀ b, a ≤ b → b ∈ U) ∧ (∀ a ∈ V, ∀ b, a ≤ b → b ∈ V) ∧
      ∀ y, x ≤ y → y = x := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin X
  let tier (a : X) : ℕ := if a = x then 3 else if a ∈ U then 2 else if a ∈ V then 1 else 0
  have groups (a : X) :
      (2 ≤ tier a ↔ a ∈ U) ∧ (1 ≤ tier a ↔ a ∈ V) ∧ (3 ≤ tier a ↔ a = x) := by
    by_cases ha : a = x
    · subst a
      simp [tier, hx, hUV hx]
    by_cases hu : a ∈ U
    · simp [tier, ha, hu, hUV hu]
    by_cases hv : a ∈ V <;> simp [tier, ha, hu, hv]
  let key (a : X) : ℕ ×ₗ Fin n := toLex (tier a, e a)
  have inj : Function.Injective key := by
    intro a b h
    exact e.injective (congrArg (fun p : ℕ ×ₗ Fin n ↦ (ofLex p).2) h)
  let o : LinearOrder X := LinearOrder.lift' key inj
  have mono : Monotone tier := fun a b h ↦ Prod.Lex.monotone_fst (key a) (key b) h
  refine ⟨o, ?_, ?_, ?_⟩
  · intro a ha b h
    exact (groups b).1.mp (((groups a).1.mpr ha).trans (mono h))
  · intro a ha b h
    exact (groups b).2.1.mp (((groups a).2.1.mpr ha).trans (mono h))
  · intro y h
    exact (groups y).2.2.mp (((groups x).2.2.mpr rfl).trans (mono h))

/-- If a full menu contains every term ranked above any of its offers, its choice is stable.
The improvement menu may add terms of unmatched doctors. The staffing rule rejects all of
these additions, so IRC lets us discard them. -/
private theorem stable_choice_of_upper_menu [Finite X] [LinearOrder X]
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hFeas : ∀ Y, Set.InjOn seller (C Y)) (hRIRC : R.Consistent) (hCIRC : C.Consistent)
    {Y : Set X} (hY : RepresentsFinalRoster seller R Y)
    (hUpper : ∀ a ∈ Y, ∀ b, a ≤ b → b ∈ Y) :
    (rosterMarket seller C).Stable (C Y) := by
  have hImage := (hRoster Y).trans (hY.roster_eq hRIRC)
  obtain ⟨A, hA⟩ := RosterAssignment.exists_terms_eq (hFeas Y) hImage
  rw [← hA, rosterMarket_stable_terms_iff seller hFeas hCIRC]
  have hFull : RepresentsFinalRoster seller R (Y ∪ A.improvementMenu) :=
    hY.mono Set.subset_union_left
  have hSub : C (Y ∪ A.improvementMenu) ⊆ Y := by
    intro z hz
    rcases C.choose_subset _ hz with hzY | hzI
    · exact hzY
    have hzW : seller z ∈ R (Set.range seller) := by
      rw [← hFull.roster_eq hRIRC, ← hRoster]
      exact Set.mem_image_of_mem seller hz
    let i : R (Set.range seller) := ⟨seller z, hzW⟩
    have hi : (A i).1 ∈ C Y := hA ▸ A.term_mem_terms i
    exact hUpper _ (C.choose_subset Y hi) z (hzI i rfl)
  have hEq : C (Y ∪ A.improvementMenu) = A.terms :=
    (hCIRC hSub Set.subset_union_left).symm.trans hA.symm
  exact (hCIRC (hEq.le.trans A.terms_subset_improvementMenu) Set.subset_union_right).trans hEq

/-- A term chosen alongside a stable assignment cannot improve on the doctor's incumbent
term. Otherwise it survives contraction to a singleton deviation and blocks. -/
private theorem chosen_le_incumbent [LinearOrder X] {D : ChoiceFunction X}
    (hD : D.Substitutable) {P Y : Set X} (hP : (rosterMarket seller D).Stable P)
    (hPY : P ⊆ Y) {z w : X} (hz : z ∈ D Y) (hw : w ∈ P) (hs : seller z = seller w) :
    z ≤ w := by
  by_contra h
  have hInj : Set.InjOn seller P :=
    hP.manyToOneFeasible _ (rosterMarket_sellersUnitDemand seller D)
  have hzD : z ∈ D (insert z P) :=
    hD.mem_of_subset (Set.insert_subset_iff.mpr ⟨D.choose_subset _ hz, hPY⟩) hz
      (Set.mem_insert _ _)
  have hzS : z ∈ (rosterMarket seller D).choiceS (seller z) (insert z P) := by
    refine (mem_rosterMarket_choiceS_iff seller D).mpr ⟨Set.mem_insert _ _, rfl, ?_⟩
    intro t ht htz
    change t ≤ z
    rcases Set.mem_insert_iff.mp ht with rfl | ht
    · exact le_rfl
    · rw [hInj ht hw (htz.trans hs)]
      exact le_of_not_ge h
  have hzP := (rosterMarket seller D).not_blocking_singleton hP hzD hzS
  exact h (hInj hzP hw hs).le

/-- At each profile a single substitutable completion preserves all original stable outcomes.
The completion can depend on the profile. Only inclusion is required, and IRC is not assumed.
The reverse inclusion follows from `rosterMarket_stable_of_substitutable_completion`. -/
def HasProfilewiseRosterPreservation (seller : X → S) (C : ChoiceFunction X) : Prop :=
  ∀ p : ∀ i, LinearOrder {x : X // seller x = i}, letI := p
    ∃ D : ChoiceFunction X, C.IsCompletionOf seller D ∧ D.Substitutable ∧
      ∀ Y : Set X, (rosterMarket seller C).Stable Y → (rosterMarket seller D).Stable Y

/-- Preserving the stable outcomes profile by profile forces full-roster contraction.
This direction uses IRC of the staffing rule but does not require its substitutability. -/
theorem fullRosterContraction_of_profilewise_preservation [Finite X]
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hFeas : ∀ Y, Set.InjOn seller (C Y)) (hRIRC : R.Consistent) (hCIRC : C.Consistent)
    (hPres : HasProfilewiseRosterPreservation seller C) :
    FullRosterContraction seller R C := by
  intro U V hUV hU x hx
  obtain ⟨o, hUp, hVp, hTop⟩ := exists_nested_menu_order hUV hx.2
  let _ := o
  obtain ⟨D, hComp, hD, hKeep⟩ := hPres (fun i ↦
    inferInstanceAs (LinearOrder {z : X // seller z = i}))
  have hA := hKeep _ (stable_choice_of_upper_menu hRoster hFeas hRIRC hCIRC (hU.mono hUV) hVp)
  have hB := hKeep _ (stable_choice_of_upper_menu hRoster hFeas hRIRC hCIRC hU hUp)
  -- Each term chosen from the union is weakly below both incumbents of its doctor.
  -- Hence two chosen terms for the same doctor would be weakly below one another.
  let Y := C V ∪ C U
  have bound {z w : X} (hz : z ∈ D Y) (hw : w ∈ Y) (hs : seller z = seller w) : z ≤ w := by
    rcases hw with hw | hw
    · exact chosen_le_incumbent hD hA Set.subset_union_left hz hw hs
    · exact chosen_le_incumbent hD hB Set.subset_union_right hz hw hs
  have hInj : Set.InjOn seller (D Y) := by
    intro z hz w hw hs
    exact le_antisymm (bound hz (D.choose_subset _ hw) hs)
      (bound hw (D.choose_subset _ hz) hs.symm)
  -- Feasibility forces agreement on the union. IRC then recovers the choice from V.
  have hEq : D Y = C V :=
    (hComp.eq_of_injOn hInj).trans (hCIRC Set.subset_union_left
      (Set.union_subset (C.choose_subset V) ((C.choose_subset U).trans hUV)))
  -- The doctor of x is also hired from U. Only x can rank at least as high as x.
  have hxD : x ∈ D Y := hEq.symm ▸ hx.1
  have hi : seller x ∈ seller '' C U := by
    rw [hRoster, hU.roster_eq hRIRC, ← (hU.mono hUV).roster_eq hRIRC, ← hRoster]
    exact Set.mem_image_of_mem seller hx.1
  obtain ⟨y, hy, hyx⟩ := hi
  exact hTop y (bound hxD (Or.inr hy) hyx.symm) ▸ hy

/-- Full-roster contraction exactly characterizes profile-by-profile preservation. -/
theorem fullRosterContraction_iff_profilewise_preservation [Finite X]
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hFeas : ∀ Y, Set.InjOn seller (C Y))
    (hRSub : R.Substitutable) (hRIRC : R.Consistent) (hCIRC : C.Consistent) :
    FullRosterContraction seller R C ↔ HasProfilewiseRosterPreservation seller C := by
  refine ⟨?_, fullRosterContraction_of_profilewise_preservation hRoster hFeas hRIRC hCIRC⟩
  intro hFull p
  obtain ⟨D, hComp, hSub, -, hAll⟩ :=
    exists_uniform_completion_of_fullRosterContraction hRoster hFeas hRSub hRIRC hCIRC hFull
  exact ⟨D, hComp, hSub, fun Y ↦ (hAll p Y).mp⟩

/-- Allowing the completion to depend on doctor rankings gives no extra power.
Whenever each profile admits preservation, a single substitutable IRC completion gives
exactly the original stable set at every profile. -/
theorem profilewise_preservation_iff_uniform_preservation [Finite X]
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hFeas : ∀ Y, Set.InjOn seller (C Y))
    (hRSub : R.Substitutable) (hRIRC : R.Consistent) (hCIRC : C.Consistent) :
    HasProfilewiseRosterPreservation seller C ↔
      ∃ D : ChoiceFunction X, C.IsCompletionOf seller D ∧ D.Substitutable ∧ D.Consistent ∧
        ∀ p : ∀ i, LinearOrder {x : X // seller x = i}, letI := p
          ∀ Y : Set X, (rosterMarket seller C).Stable Y ↔ (rosterMarket seller D).Stable Y := by
  constructor
  · intro hPres
    exact exists_uniform_completion_of_fullRosterContraction hRoster hFeas hRSub hRIRC hCIRC
      (fullRosterContraction_of_profilewise_preservation hRoster hFeas hRIRC hCIRC hPres)
  · rintro ⟨D, hComp, hSub, -, hAll⟩ p
    exact ⟨D, hComp, hSub, fun Y ↦ (hAll p Y).mp⟩

/-! ## The greatest uniformly preserving completion

For a fixed completion, each contract it chooses can be tested at a different profile.
On a full menu rank that contract first and keep the menu above all outside offers.
The original choice is stable, so the contract cannot be a profitable deviation.
This forces agreement on full menus. On all other menus substitutability bounds the
completion by the offers of the doctors selected by the staffing rule.
-/

variable {D : ChoiceFunction X}

/-- The same rule `D` preserves every original stable assignment at every doctor profile.
Completion and substitutability are separate hypotheses. -/
def PreservesRosterStability (seller : X → S) (C D : ChoiceFunction X) : Prop :=
  ∀ p : ∀ i, LinearOrder {x : X // seller x = i}, letI := p
    ∀ A : Set X, (rosterMarket seller C).Stable A → (rosterMarket seller D).Stable A

/-- For a substitutable completion, preservation implies exact equality at every profile.
The completion need not satisfy IRC. -/
theorem PreservesRosterStability.stable_iff
    (h : PreservesRosterStability seller C D)
    (hComp : C.IsCompletionOf seller D) (hD : D.Substitutable)
    [p : ∀ i, LinearOrder {x : X // seller x = i}] {A : Set X} :
    (rosterMarket seller C).Stable A ↔ (rosterMarket seller D).Stable A :=
  ⟨h p A, rosterMarket_stable_of_substitutable_completion hComp hD⟩

/-- Every original stable assignment hires the final roster. Thus agreement on full
menus covers both that assignment and every menu used to test a blocking set. -/
theorem preservesRosterStability_of_agree_on_full
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hRSub : R.Substitutable) (hRIRC : R.Consistent)
    (hAgree : ∀ Y, RepresentsFinalRoster seller R Y → D Y = C Y) :
    PreservesRosterStability seller C D := by
  intro p
  let _ := p
  intro A hA
  have hFull : RepresentsFinalRoster seller R A := by
    obtain ⟨a, ha⟩ := exists_rosterAssignment_of_stable seller hRoster hRSub hRIRC
      (ChoiceFunction.isCompletionOf_refl seller C) hA
    change R (Set.range seller) ⊆ seller '' A
    rw [← ha, a.image_terms]
  refine ⟨⟨?_, hA.1.2⟩, ?_⟩
  · intro b
    change D A = _
    rw [hAgree A hFull]
    exact hA.1.1 b
  · rintro Z ⟨hne, hdisj, hB, hS⟩
    apply hA.2 Z
    refine ⟨hne, hdisj, ?_, hS⟩
    intro b
    change _ ⊆ C (A ∪ Z)
    rw [← hAgree _ (hFull.mono Set.subset_union_left)]
    exact hB b

/-- A single substitutable completion preserves every original stable assignment
at every profile exactly when it agrees with the original choice on full menus. -/
theorem preservesRosterStability_iff_agree_on_full [Finite X]
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hFeas : ∀ Y, Set.InjOn seller (C Y))
    (hRSub : R.Substitutable) (hRIRC : R.Consistent) (hCIRC : C.Consistent)
    (hComp : C.IsCompletionOf seller D) (hD : D.Substitutable) :
    PreservesRosterStability seller C D ↔
      ∀ Y, RepresentsFinalRoster seller R Y → D Y = C Y := by
  refine ⟨?_, preservesRosterStability_of_agree_on_full hRoster hRSub hRIRC⟩
  intro h Y hY
  apply hComp.eq_of_injOn
  apply (hFeas Y).mono
  intro x hx
  have hxY := D.choose_subset Y hx
  obtain ⟨o, hUp, -, hTop⟩ := exists_nested_menu_order (Set.Subset.refl Y) hxY
  let _ := o
  have hStable := h (fun i ↦ inferInstanceAs (LinearOrder {z : X // seller z = i})) _
    (stable_choice_of_upper_menu hRoster hFeas hRIRC hCIRC hY hUp)
  apply (rosterMarket seller D).not_blocking_singleton hStable
  · exact hD.mem_of_subset (Set.insert_subset_iff.mpr ⟨hxY, C.choose_subset Y⟩) hx
      (Set.mem_insert _ _)
  · refine (mem_rosterMarket_choiceS_iff seller D).mpr ⟨Set.mem_insert _ _, rfl, ?_⟩
    intro y _ _
    change y ≤ x
    exact (le_total y x).elim id fun hxy ↦ (hTop y hxy).le

/-- A completed choice below the original on full menus must agree there.
Elsewhere, a substitutable completion can take only offers of selected doctors. -/
theorem le_uniformRosterCompletion_iff_agree_on_full
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hFeas : ∀ Y, Set.InjOn seller (C Y)) (hCIRC : C.Consistent)
    (hComp : C.IsCompletionOf seller D) (hD : D.Substitutable) :
    D ≤ uniformRosterCompletion seller R C ↔
      ∀ Y, RepresentsFinalRoster seller R Y → D Y = C Y := by
  classical
  constructor
  · intro h Y hY
    have hSub := h Y
    rw [uniformRosterCompletion_eq_of_full hY] at hSub
    exact hComp.eq_of_injOn ((hFeas Y).mono hSub)
  · intro h Y x hx
    by_cases hY : RepresentsFinalRoster seller R Y
    · rw [uniformRosterCompletion_eq_of_full hY, ← h Y hY]
      exact hx
    rw [uniformRosterCompletion_eq_of_partial hY, ← hRoster]
    have hxY := D.choose_subset Y hx
    refine ⟨hxY, ?_⟩
    -- A term of an unselected doctor would survive contraction to a feasible menu.
    by_contra hi
    have hxC : x ∉ C Y := fun hxc ↦ hi ⟨x, hxc, rfl⟩
    have hInj : Set.InjOn seller (insert x (C Y)) :=
      (Set.injOn_insert hxC).mpr ⟨hFeas Y, hi⟩
    have hSub : insert x (C Y) ⊆ Y := Set.insert_subset_iff.mpr ⟨hxY, C.choose_subset Y⟩
    have hxD := hD.mem_of_subset hSub hx (Set.mem_insert _ _)
    rw [hComp.eq_of_injOn_menu hInj, hCIRC (Set.subset_insert _ _) hSub] at hxD
    exact hxC hxD

/-- Among substitutable completions, uniform preservation is exactly the pointwise
upper bound given by `uniformRosterCompletion`. -/
theorem preservesRosterStability_iff_le_uniformRosterCompletion [Finite X]
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hFeas : ∀ Y, Set.InjOn seller (C Y))
    (hRSub : R.Substitutable) (hRIRC : R.Consistent) (hCIRC : C.Consistent)
    (hComp : C.IsCompletionOf seller D) (hD : D.Substitutable) :
    PreservesRosterStability seller C D ↔ D ≤ uniformRosterCompletion seller R C :=
  (preservesRosterStability_iff_agree_on_full hRoster hFeas hRSub hRIRC hCIRC hComp hD).trans
    (le_uniformRosterCompletion_iff_agree_on_full hRoster hFeas hCIRC hComp hD).symm

/-- Under full-roster contraction, the constructed completion is greatest by inclusion
on every menu among all substitutable completions preserving stability at every profile.
It satisfies IRC even though the competing completions need not. -/
theorem isGreatest_uniformRosterCompletion [Finite X]
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hFeas : ∀ Y, Set.InjOn seller (C Y))
    (hRSub : R.Substitutable) (hRIRC : R.Consistent) (hCIRC : C.Consistent)
    (hFull : FullRosterContraction seller R C) :
    IsGreatest {D | C.IsCompletionOf seller D ∧ D.Substitutable ∧
      PreservesRosterStability seller C D} (uniformRosterCompletion seller R C) := by
  refine ⟨⟨uniformRosterCompletion_isCompletionOf hRoster,
    uniformRosterCompletion_substitutable hRoster hRSub hFull,
    preservesRosterStability_of_agree_on_full hRoster hRSub hRIRC
      (fun _ hY ↦ uniformRosterCompletion_eq_of_full hY)⟩, ?_⟩
  rintro D ⟨hComp, hD, hPres⟩
  exact (preservesRosterStability_iff_le_uniformRosterCompletion
    hRoster hFeas hRSub hRIRC hCIRC hComp hD).mp hPres

end MathEconLib.Matching
