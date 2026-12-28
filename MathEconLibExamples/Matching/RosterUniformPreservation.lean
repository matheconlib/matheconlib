/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import MathEconLib.Matching.Contracts.RosterUniformPreservation
import Mathlib.Tactic.Tauto

/-!
# A completion that changes its choice on just one menu

Doctor A offers terms `a` and `a'`. Doctor B offers only `b`. Hire every represented doctor.
When both A terms are available, choose `a` if B is present and `a'` otherwise. Removing
`b` from the three-term menu makes the hospital drop `a`, violating substitutability.

The uniform completion keeps both A terms when B is absent. It preserves the stable set
under either ranking. The assignment `{a, b}` is always stable, while `{a', b}` is stable
exactly when A prefers `a'`.
In this example the greatest uniformly preserving completion is also the only one.
-/

@[expose] public section

namespace MathEconLibExamples.Matching.RosterUniformPreservation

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

theorem staff_substitutable : staff.Substitutable :=
  ChoiceFunction.substitutable_iff_chernoff.mpr (by intro U V _ z h; exact h.2)

theorem staff_consistent : staff.Consistent := by
  intro V U h₁ h₂
  exact Set.Subset.antisymm h₂ h₁

/-- When A offers both terms, the hospital chooses `a` exactly when B is present. -/
def accepts (Y : Set Term) : Term → Prop
  | a => b ∈ Y ∨ a' ∉ Y
  | a' => b ∉ Y ∨ a ∉ Y
  | b => True

/-- The original hospital rule always takes a sole offer from a doctor. -/
def hospital : ChoiceFunction Term where
  toFun Y := {z ∈ Y | accepts Y z}
  choose_subset _ _ hz := hz.1

theorem mem_hospital {Y : Set Term} {z : Term} :
    z ∈ hospital Y ↔ z ∈ Y ∧ accepts Y z := Iff.rfl

theorem roster (Y : Set Term) : doctor '' hospital Y = staff (doctor '' Y) := by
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

theorem feasible (Y : Set Term) : Set.InjOn doctor (hospital Y) := by
  intro x hx y hy hxy
  cases x <;> cases y <;> simp [mem_hospital, accepts, doctor] at hx hy hxy ⊢ <;> tauto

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

private theorem b_mem_of_full {Y : Set Term} (hY : RepresentsFinalRoster doctor staff Y) :
    b ∈ Y := by
  obtain ⟨z, hz, he⟩ := hY (show true ∈ staff (Set.range doctor) from ⟨b, rfl⟩)
  exact eq_b he ▸ hz

/-- On a full menu B is present, so the ranking of A's terms is fixed. -/
theorem full : FullRosterContraction doctor staff hospital := by
  intro U V hUV hU z hz
  have hb := b_mem_of_full hU
  have h := (mem_hospital.mp hz.1).2
  refine mem_hospital.mpr ⟨hz.2, ?_⟩
  cases z with
  | a => exact Or.inl hb
  | a' =>
    have ha : b ∉ V ∨ a ∉ V := h
    exact Or.inr fun hu ↦ ha.resolve_left (not_not.mpr (hUV hb)) (hUV hu)
  | b => trivial

theorem hospital_pair : hospital {a, a'} = {a'} := by
  ext z
  cases z <;> simp [mem_hospital, accepts]

theorem hospital_all : hospital Set.univ = {a, b} := by
  ext z
  cases z <;> simp [mem_hospital, accepts]

theorem not_substitutable : ¬hospital.Substitutable := by
  intro h
  have ha : a ∈ hospital Set.univ := by rw [hospital_all]; exact Set.mem_insert _ _
  have hbad : a ∈ hospital {a, a'} :=
    h.mem_of_subset (Set.subset_univ _) ha (Set.mem_insert _ _)
  rw [hospital_pair] at hbad
  simp at hbad

/-- Both A terms are retained on the menu where the original rule loses `a`. -/
theorem completion_pair : uniformRosterCompletion doctor staff hospital {a, a'} = {a, a'} := by
  have hp : ¬RepresentsFinalRoster doctor staff {a, a'} := by
    intro h
    have := b_mem_of_full h
    simp at this
  rw [uniformRosterCompletion_eq_of_partial hp]
  exact Set.Subset.antisymm (fun _ h ↦ h.1) fun z hz ↦ ⟨hz, z, hz, rfl⟩

theorem completion_all : uniformRosterCompletion doctor staff hospital Set.univ = {a, b} := by
  have hf : RepresentsFinalRoster doctor staff Set.univ := by
    rintro _ ⟨z, rfl⟩
    exact ⟨z, Set.mem_univ _, rfl⟩
  rw [uniformRosterCompletion_eq_of_full hf, hospital_all]

/-- Apply the construction before choosing any doctor orders. -/
theorem completion_properties :
    hospital.IsCompletionOf doctor (uniformRosterCompletion doctor staff hospital) ∧
      (uniformRosterCompletion doctor staff hospital).Substitutable ∧
      (uniformRosterCompletion doctor staff hospital).Consistent :=
  ⟨uniformRosterCompletion_isCompletionOf roster,
    uniformRosterCompletion_substitutable roster staff_substitutable full,
    uniformRosterCompletion_consistent roster staff_consistent consistent⟩

/-- On all seven other menus the original and completed rules agree. -/
theorem completion_eq_of_ne_pair {Y : Set Term} (hY : Y ≠ {a, a'}) :
    uniformRosterCompletion doctor staff hospital Y = hospital Y := by
  by_cases hf : RepresentsFinalRoster doctor staff Y
  · exact uniformRosterCompletion_eq_of_full hf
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

/-- In this example preservation even determines the completion uniquely.
The greatest completion forces agreement on the other seven menus, and keeping
`a` when `b` disappears then forces both of A's terms on the remaining menu. -/
theorem unique_preserving_completion {D : ChoiceFunction Term}
    (hComp : hospital.IsCompletionOf doctor D) (hD : D.Substitutable)
    (hPres : PreservesRosterStability doctor hospital D) :
    D = uniformRosterCompletion doctor staff hospital := by
  have hGreat := isGreatest_uniformRosterCompletion roster feasible staff_substitutable
    staff_consistent consistent full
  have hLe : D ≤ uniformRosterCompletion doctor staff hospital :=
    hGreat.2 ⟨hComp, hD, hPres⟩
  have agree (Y : Set Term) (hY : Y ≠ {a, a'}) : D Y = hospital Y := by
    have hSub := hLe Y
    rw [completion_eq_of_ne_pair hY] at hSub
    exact hComp.eq_of_injOn ((feasible Y).mono hSub)
  have hAll : D Set.univ = {a, b} := by
    have hne : (Set.univ : Set Term) ≠ {a, a'} := by
      intro he
      have hb : b ∈ ({a, a'} : Set Term) := he ▸ Set.mem_univ b
      simp at hb
    exact (agree _ hne).trans hospital_all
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
    have only (z : Term) (hz : z ∈ D {a, a'}) : z = a := by
      rcases Set.mem_insert_iff.mp (D.choose_subset _ hz) with hz' | hz'
      · exact hz'
      · exact (h (Set.mem_singleton_iff.mp hz' ▸ hz)).elim
    have hInj : Set.InjOn doctor (D {a, a'}) :=
      fun x hx y hy _ ↦ (only x hx).trans (only y hy).symm
    rw [hComp.eq_of_injOn hInj, hospital_pair] at ha
    simp at ha
  · exact (agree Y hY).trans (completion_eq_of_ne_pair hY).symm

/-- The term `a` as an element of A's set of contracts. -/
def aTerm : {z : Term // doctor z = false} := ⟨a, rfl⟩

/-- A's alternative term. -/
def altTerm : {z : Term // doctor z = false} := ⟨a', rfl⟩

private def plan (t : {z : Term // doctor z = false}) :
    RosterAssignment doctor (staff (Set.range doctor))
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

/-- If A receives `a`, the hospital rejects any deviation to `a'` in the presence of `b`. -/
theorem stable_ab :
    letI := p
    (rosterMarket doctor hospital).Stable {a, b} := by
  let _ := p
  change (rosterMarket doctor hospital).Stable {aTerm.1, b}
  rw [← plan_terms aTerm, rosterMarket_stable_terms_iff doctor feasible consistent, plan_terms]
  have ha := (a_mem_menu p aTerm).mpr le_rfl
  have hb : b ∈ (plan aTerm).improvementMenu :=
    (plan aTerm).terms_subset_improvementMenu (by
      rw [plan_terms]
      exact Set.mem_insert_of_mem _ (Set.mem_singleton _))
  change hospital (plan aTerm).improvementMenu = {a, b}
  ext z
  cases z <;> simp [mem_hospital, accepts, ha, hb]

/-- The alternative assignment survives exactly when A declines the deviation to `a`. -/
theorem stable_alt_iff :
    letI := p
    (rosterMarket doctor hospital).Stable {a', b} ↔ aTerm < altTerm := by
  let _ := p
  change (rosterMarket doctor hospital).Stable {altTerm.1, b} ↔ _
  rw [← plan_terms altTerm, rosterMarket_stable_terms_iff doctor feasible consistent, plan_terms]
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

/-- These are all the stable assignments of the original market. -/
theorem stable_iff (Y : Set Term) :
    letI := p
    (rosterMarket doctor hospital).Stable Y ↔
      Y = {a, b} ∨ Y = {a', b} ∧ aTerm < altTerm := by
  let _ := p
  constructor
  · intro hs
    obtain ⟨A, rfl⟩ := exists_rosterAssignment_of_stable doctor roster staff_substitutable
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

/-- The same completion reproduces both stable sets as A's ranking varies. -/
theorem stable_completion_iff (Y : Set Term) :
    letI := p
    (rosterMarket doctor (uniformRosterCompletion doctor staff hospital)).Stable Y ↔
      Y = {a, b} ∨ Y = {a', b} ∧ aTerm < altTerm := by
  let _ := p
  exact (rosterMarket_stable_uniformRosterCompletion_iff roster feasible staff_substitutable
    staff_consistent consistent full).trans (stable_iff p Y)

end MathEconLibExamples.Matching.RosterUniformPreservation
