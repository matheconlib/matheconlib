/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import MathEconLib.Matching.Contracts.UniformPreservation
import Mathlib.Tactic.Tauto

/-!
# A completion that changes its choice on just one menu

A hospital hires every doctor who has an offer. Doctor A can work on terms `a` or `a'`,
and doctor B on term `b`. When both of A's terms are available the hospital chooses
`a` if B is present and `a'` otherwise. Removing `b` makes the hospital drop `a` even
though `a` is still on offer. This violates substitutability.

Suppose A prefers `a'`. The assignment `{a, b}` is stable because the hospital rejects
`a'` when `b` is present. Taking every offer would restore substitutability, but then
A and the hospital could block `{a, b}` with `a'`. See `alt_blocks_ab_allTermsOfChosenDoctors`.

The canonical completion takes both of A's terms on `{a, a'}` alone. This keeps `a`
chosen when `b` is removed. The change cannot affect a blocking test at a stable
assignment, since every such test still includes `b`. The other seven menus are
unchanged. This is the unique substitutable completion preserving every original
stable assignment under both rankings. The assignment `{a, b}` is always stable.
The other possibility, `{a', b}`, is stable exactly when A prefers `a'`.
-/

@[expose] public section

namespace MathEconLibExamples.Matching.UniformPreservation

open MathEconLib.Choice MathEconLib.Matching

/-- A has two terms and B has one. -/
inductive Term
  | a | a' | b
  deriving DecidableEq

open Term

instance : Fintype Term where
  elems := {a, a', b}
  complete z := by cases z <;> simp

/-- The doctors are A (`false`) and B (`true`). -/
def doctor : Term → Bool
  | a | a' => false
  | b => true

/-- Hire all represented doctors. -/
def staff : ChoiceFunction Bool := ⟨id, fun _ ↦ Set.Subset.rfl⟩

/-- Every doctor still represented after a menu reduction stays hired. -/
theorem staff_substitutable : staff.Substitutable :=
  ChoiceFunction.substitutable_iff_chernoff.mpr (by intro U V _ z h; exact h.2)

/-- Staffing satisfies IRC because it rejects no represented doctor. -/
theorem staff_consistent : staff.Consistent := by
  intro V U h₁ h₂
  exact Set.Subset.antisymm h₂ h₁

/-- The hospital's test for an offered term. It accepts `b` and any sole offer from A.
When A offers both terms, it accepts `a` if B is present and `a'` otherwise. -/
def accepts (Y : Set Term) : Term → Prop
  | a => b ∈ Y ∨ a' ∉ Y
  | a' => b ∉ Y ∨ a ∉ Y
  | b => True

/-- Choose one term for each represented doctor. B's presence determines which
term the hospital takes when A offers both. -/
def hospital : ChoiceFunction Term where
  toFun Y := {z ∈ Y | accepts Y z}
  choose_subset _ _ hz := hz.1

/-- A term is chosen exactly when it is offered and passes the hospital's test. -/
theorem mem_hospital {Y : Set Term} {z : Term} :
    z ∈ hospital Y ↔ z ∈ Y ∧ accepts Y z := Iff.rfl

/-- Regardless of the terms offered, the hospital hires all represented doctors. -/
theorem hiring (Y : Set Term) : doctor '' hospital Y = staff (doctor '' Y) := by
  refine Set.Subset.antisymm (Set.image_mono (hospital.choose_subset Y)) ?_
  rintro _ ⟨z, hz, rfl⟩
  cases z with
  | a =>
    by_cases hb : b ∈ Y
    · exact ⟨a, ⟨hz, Or.inl hb⟩, rfl⟩
    by_cases ha' : a' ∈ Y
    · exact ⟨a', ⟨ha', Or.inl hb⟩, rfl⟩
    · exact ⟨a, ⟨hz, Or.inr ha'⟩, rfl⟩
  | a' =>
    by_cases hb : b ∈ Y
    · by_cases ha : a ∈ Y
      · exact ⟨a, ⟨ha, Or.inl hb⟩, rfl⟩
      · exact ⟨a', ⟨hz, Or.inr ha⟩, rfl⟩
    · exact ⟨a', ⟨hz, Or.inl hb⟩, rfl⟩
  | b => exact ⟨b, ⟨hz, trivial⟩, rfl⟩

/-- The original hospital never chooses two terms of the same doctor. -/
theorem feasible (Y : Set Term) : Set.InjOn doctor (hospital Y) := by
  intro x hx y hy hxy
  cases x <;> cases y <;> simp [mem_hospital, accepts, doctor] at hx hy hxy ⊢ <;> tauto

/-- Removing rejected offers leaves the hospital's choice unchanged. -/
theorem consistent : hospital.Consistent := by
  intro V U hkeep hUV
  have subA : a ∈ U → a ∈ V := fun h ↦ hUV h
  have subA' : a' ∈ U → a' ∈ V := fun h ↦ hUV h
  have subB : b ∈ U → b ∈ V := fun h ↦ hUV h
  have keepA : a ∈ V → b ∈ V ∨ a' ∉ V → a ∈ U :=
    fun ha h ↦ hkeep (show a ∈ hospital V from ⟨ha, h⟩)
  have keepA' : a' ∈ V → b ∉ V ∨ a ∉ V → a' ∈ U :=
    fun ha h ↦ hkeep (show a' ∈ hospital V from ⟨ha, h⟩)
  have keepB : b ∈ V → b ∈ U :=
    fun hb ↦ hkeep (show b ∈ hospital V from ⟨hb, trivial⟩)
  ext z
  cases z <;> simp only [mem_hospital, accepts] <;> tauto

private theorem eq_b {z : Term} (h : doctor z = true) : z = b := by
  cases z <;> simp_all [doctor]

private theorem a_or_alt {z : Term} (h : doctor z = false) : z = a ∨ z = a' := by
  cases z <;> simp_all [doctor]

private theorem b_mem_of_covers {Y : Set Term} (hY : Covers doctor (staff (Set.range doctor)) Y) :
    b ∈ Y := by
  obtain ⟨z, hz, he⟩ := hY (show true ∈ staff (Set.range doctor) from ⟨b, rfl⟩)
  exact eq_b he ▸ hz

/-- On menus covering A and B, so the hospital always gives `a` priority over `a'`.
Consequently every chosen term that survives a reduction to a covering menu stays chosen. -/
theorem substitutableOn_covers :
    hospital.SubstitutableOn (Covers doctor (staff (Set.range doctor))) := by
  intro U V hUV hU _ z hz
  have hb := b_mem_of_covers hU
  have h := (mem_hospital.mp hz.1).2
  refine mem_hospital.mpr ⟨hz.2, ?_⟩
  cases z with
  | a => exact Or.inl hb
  | a' =>
    have ha : b ∉ V ∨ a ∉ V := h
    exact Or.inr fun hu ↦ ha.resolve_left (not_not.mpr (hUV hb)) (hUV hu)
  | b => trivial

/-- Without B, the hospital selects `a'` over `a`. -/
theorem hospital_pair : hospital {a, a'} = {a'} := by
  ext z
  cases z <;> simp [mem_hospital, accepts]

/-- With all three offers present the hospital selects `a` and `b`. -/
theorem hospital_all : hospital Set.univ = {a, b} := by
  ext z
  cases z <;> simp [mem_hospital, accepts]

/-- Removing `b` from the grand menu makes the hospital reject the still available `a`. -/
theorem not_substitutable : ¬hospital.Substitutable := by
  intro h
  have ha : a ∈ hospital Set.univ := by rw [hospital_all]; exact Set.mem_insert _ _
  have hbad : a ∈ hospital {a, a'} :=
    h.mem_of_subset (Set.subset_univ _) ha (Set.mem_insert _ _)
  rw [hospital_pair] at hbad
  simp at hbad

/-- Both A terms are retained on the menu where the original rule loses `a`. -/
theorem completion_pair : uniformCompletion doctor staff hospital {a, a'} = {a, a'} := by
  have hp : ¬Covers doctor (staff (Set.range doctor)) {a, a'} := by
    intro h
    have := b_mem_of_covers h
    simp at this
  rw [uniformCompletion_eq_of_not_covers hp]
  exact Set.Subset.antisymm (fun _ h ↦ h.1) fun z hz ↦ ⟨hz, z, hz, rfl⟩

/-- The canonical completion keeps the grand-menu choice `{a, b}`. -/
theorem completion_all : uniformCompletion doctor staff hospital Set.univ = {a, b} := by
  have hf : Covers doctor (staff (Set.range doctor)) Set.univ := by
    rintro _ ⟨z, rfl⟩
    exact ⟨z, Set.mem_univ _, rfl⟩
  rw [uniformCompletion_eq_of_covers hf, hospital_all]

/-- Before rankings are specified, the canonical rule is already a substitutable
completion satisfying IRC. -/
theorem completion_properties :
    hospital.IsCompletionOf doctor (uniformCompletion doctor staff hospital) ∧
      (uniformCompletion doctor staff hospital).Substitutable ∧
      (uniformCompletion doctor staff hospital).Consistent :=
  ⟨uniformCompletion_isCompletionOf hiring,
    uniformCompletion_substitutable hiring staff_substitutable substitutableOn_covers,
    uniformCompletion_consistent hiring consistent⟩

/-- On all seven other menus the original and completed rules agree. -/
theorem completion_eq_of_ne_pair {Y : Set Term} (hY : Y ≠ {a, a'}) :
    uniformCompletion doctor staff hospital Y = hospital Y := by
  by_cases hf : Covers doctor (staff (Set.range doctor)) Y
  · exact uniformCompletion_eq_of_covers hf
  have missing (ha : a ∈ Y) (ha' : a' ∈ Y) : False := by
    by_cases hb : b ∈ Y
    · apply hf
      rintro _ ⟨z, rfl⟩
      exact ⟨z, by cases z <;> assumption, rfl⟩
    · apply hY
      ext z
      cases z <;> simp [ha, ha', hb]
  apply completion_properties.1.eq_of_injOn_menu
  intro x hx y hy he
  cases x <;> cases y <;> first
    | rfl
    | exact (missing hx hy).elim
    | exact (missing hy hx).elim
    | simp [doctor] at he

/-- Among substitutable completions, preservation under both rankings uniquely
determines the canonical rule. The pointwise bound forces agreement on the other seven
menus. Substitutability keeps `a` when `b` disappears, so completion forces both A terms
on `{a, a'}`. -/
theorem unique_preserving_completion {D : ChoiceFunction Term}
    (hComp : hospital.IsCompletionOf doctor D) (hD : D.Substitutable)
    (hPres : PreservesStabilityForAllProfiles doctor hospital D) :
    D = uniformCompletion doctor staff hospital := by
  have hLe := (preservesStabilityForAllProfiles_iff_le_uniformCompletion hiring
    (fun Y _ ↦ feasible Y) staff_consistent hComp hD).mp hPres
  have agree {Y : Set Term} (hY : Y ≠ {a, a'}) : D Y = hospital Y := by
    have hSub := hLe Y
    rw [completion_eq_of_ne_pair hY] at hSub
    exact hComp.eq_of_injOn ((feasible Y).mono hSub)
  have hAll : D Set.univ = {a, b} := by
    refine (agree ?_).trans hospital_all
    intro he
    have hb : b ∈ ({a, a'} : Set Term) := he ▸ Set.mem_univ b
    simp at hb
  apply ChoiceFunction.ext
  intro Y
  by_cases hY : Y = {a, a'}
  · subst Y
    rw [completion_pair]
    have ha : a ∈ D {a, a'} :=
      hD.mem_of_subset (Set.subset_univ _) (by rw [hAll]; exact Set.mem_insert _ _)
        (Set.mem_insert _ _)
    refine Set.Subset.antisymm (D.choose_subset _) (Set.insert_subset_iff.mpr ⟨ha, ?_⟩)
    apply Set.singleton_subset_iff.mpr
    by_contra h
    have hSub : D {a, a'} ⊆ {a} := by
      intro z hz
      rcases Set.mem_insert_iff.mp (D.choose_subset _ hz) with he | he
      · exact Set.mem_singleton_iff.mpr he
      · exact (h (Set.mem_singleton_iff.mp he ▸ hz)).elim
    rw [hComp.eq_of_injOn ((Set.injOn_singleton doctor a).mono hSub), hospital_pair] at ha
    simp at ha
  · exact (agree hY).trans (completion_eq_of_ne_pair hY).symm

/-- The term `a` as an element of A's set of contracts. -/
def aTerm : {z : Term // doctor z = false} := ⟨a, rfl⟩

/-- The alternative term `a'` as an element of A's set of contracts. -/
def altTerm : {z : Term // doctor z = false} := ⟨a', rfl⟩

private def plan (t : {z : Term // doctor z = false}) :
    ContractAssignment doctor (staff (Set.range doctor))
  | ⟨false, _⟩ => t
  | ⟨true, _⟩ => ⟨b, rfl⟩

private theorem plan_terms (t : {z : Term // doctor z = false}) :
    (plan t).terms = {t.1, b} := by
  ext z
  constructor
  · rintro ⟨⟨i, hi⟩, rfl⟩
    cases i
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  · intro hz
    rcases Set.mem_insert_iff.mp hz with h | h
    · exact ⟨⟨false, ⟨a, rfl⟩⟩, h.symm⟩
    · exact ⟨⟨true, ⟨b, rfl⟩⟩, (Set.mem_singleton_iff.mp h).symm⟩

variable (p : ∀ i, LinearOrder {z : Term // doctor z = i})

private theorem a_mem_menu (t : {z : Term // doctor z = false}) :
    letI := p
    a ∈ (plan t).improvementMenu ↔ t ≤ aTerm := by
  let _ := p
  constructor
  · exact fun h ↦ h ⟨false, ⟨a, rfl⟩⟩ rfl
  · rintro h ⟨i, hi⟩ he
    cases i
    · exact h
    · cases he

/-- The grand-menu choice `{a, b}` is stable under either ranking of A's terms. -/
theorem stable_ab :
    letI := p
    (singleHospitalMarket doctor hospital).Stable {a, b} := by
  let _ := p
  have h := singleHospitalMarket_stable_choice_univ (seller := doctor) (C := hospital)
    (feasible Set.univ) consistent
  rwa [hospital_all] at h

/-- When A prefers `a'`, accepting every term of every hired doctor creates a
block against the original stable assignment `{a, b}`. The canonical completion
avoids this block by keeping the hospital's choice on the three-term menu. -/
theorem alt_blocks_ab_allTermsOfChosenDoctors :
    letI := p
    aTerm < altTerm →
      (singleHospitalMarket doctor (allTermsOfChosenDoctors doctor staff)).Blocks {a, b} {a'} := by
  let _ := p
  intro h
  let D := allTermsOfChosenDoctors doctor staff
  refine (singleHospitalMarket doctor D).blocks_singleton_iff.mpr ⟨by simp, ?_, ?_⟩
  · exact ⟨Set.mem_insert _ _, a', Set.mem_insert _ _, rfl⟩
  · change a' ∈ (singleHospitalMarket doctor D).toBuyers {aTerm.1, b}
    rw [← plan_terms aTerm, singleHospitalMarket_toBuyers_terms]
    rintro ⟨i, hi⟩ he
    cases i
    · exact h.le
    · cases he

/-- The assignment `{a', b}` is stable exactly when A prefers `a'` to `a`. Otherwise
the hospital and A would both accept `a` as a deviation. -/
theorem stable_alt_iff :
    letI := p
    (singleHospitalMarket doctor hospital).Stable {a', b} ↔ aTerm < altTerm := by
  let _ := p
  change (singleHospitalMarket doctor hospital).Stable {altTerm.1, b} ↔ _
  rw [← plan_terms altTerm,
    singleHospitalMarket_stable_terms_iff doctor feasible consistent, plan_terms]
  change hospital (plan altTerm).improvementMenu = {a', b} ↔ _
  have hb : b ∈ (plan altTerm).improvementMenu :=
    (plan altTerm).terms_subset_improvementMenu (by
      rw [plan_terms]
      exact Set.mem_insert_of_mem _ (Set.mem_singleton _))
  constructor
  · intro h
    apply lt_of_not_ge
    intro hle
    have ha : a ∈ hospital (plan altTerm).improvementMenu :=
      ⟨(a_mem_menu p altTerm).mpr hle, Or.inl hb⟩
    rw [h] at ha
    simp at ha
  · intro h
    have ha := mt (a_mem_menu p altTerm).mp (not_le.mpr h)
    have ha' : a' ∈ (plan altTerm).improvementMenu :=
      (plan altTerm).terms_subset_improvementMenu (by rw [plan_terms]; exact Set.mem_insert _ _)
    ext z
    cases z <;> simp [mem_hospital, accepts, ha, ha', hb]

/-- The original stable set always contains `{a, b}`. Its only other possible member
is `{a', b}`, which belongs exactly when A prefers `a'` to `a`. -/
theorem stable_iff (Y : Set Term) :
    letI := p
    (singleHospitalMarket doctor hospital).Stable Y ↔
      Y = {a, b} ∨ Y = {a', b} ∧ aTerm < altTerm := by
  let _ := p
  constructor
  · intro hs
    obtain ⟨A, rfl⟩ := exists_contractAssignment_of_stable doctor hiring
      staff_consistent (ChoiceFunction.isCompletionOf_refl doctor hospital) hs
    let t := A ⟨false, ⟨a, rfl⟩⟩
    have heq : A = plan t := by
      funext i
      rcases i with ⟨i, hi⟩
      cases i
      · rfl
      · exact Subtype.ext (eq_b (A ⟨true, hi⟩).2)
    have ht := a_or_alt t.2
    rw [heq, plan_terms] at hs ⊢
    rcases ht with h | h
    · exact Or.inl (by rw [h])
    · rw [h] at hs
      exact Or.inr ⟨by rw [h], (stable_alt_iff p).mp hs⟩
  · rintro (rfl | ⟨rfl, h⟩)
    · exact stable_ab p
    · exact (stable_alt_iff p).mpr h

/-- The canonical completion reproduces the original stable set under both rankings.
Only A's preference for `a'` over `a` allows the second assignment `{a', b}`. -/
theorem stable_completion_iff (Y : Set Term) :
    letI := p
    (singleHospitalMarket doctor (uniformCompletion doctor staff hospital)).Stable Y ↔
      Y = {a, b} ∨ Y = {a', b} ∧ aTerm < altTerm := by
  let _ := p
  exact (singleHospitalMarket_stable_uniformCompletion_iff hiring staff_consistent).trans
    (stable_iff p Y)

end MathEconLibExamples.Matching.UniformPreservation
