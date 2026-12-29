/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import MathEconLibExamples.Matching.RosterPartialMenu

/-!
# Two ways to violate IRC on a partial menu

These examples separate the assumptions in `uniform_preservation_with_irc_iff`.
In both, the hospital satisfies irrelevance of rejected contracts (IRC) whenever
the smaller menu represents the final roster. In the first example a rejection
changes the selected contract of a doctor on a partial menu. A single substitutable
IRC completion preserves every profile. In the second example a rejection changes
the hired doctors themselves. The hospital is substitutable but no completion
can satisfy IRC.

The two examples reuse the doctors and terms of `RosterPartialMenu` with different
staffing priorities.
-/

@[expose] public section

namespace MathEconLibExamples.Matching.RosterIRC

open MathEconLib.Choice MathEconLib.Matching
open MathEconLibExamples.Matching.RosterPartialMenu
open Term Doctor

/-! ## A change of term on a partial menu -/

/-- Hire C whenever available. Give A priority over B for a second position. -/
def priority : ChoiceFunction Doctor where
  toFun I := {i ∈ I | i = B → A ∉ I}
  choose_subset _ _ hi := hi.1

private theorem priority_sub : priority.Substitutable := by
  apply ChoiceFunction.substitutable_iff_chernoff.mpr
  intro U V hUV i hi
  exact ⟨hi.2, fun hb ha ↦ hi.1.2 hb (hUV ha)⟩

private theorem priority_irc : priority.Consistent := by
  intro V U hKeep hUV
  apply Set.Subset.antisymm
  · intro i hi
    exact ⟨hUV hi.1, fun hb ha ↦ hi.2 hb (hKeep ⟨ha, by simp⟩)⟩
  · exact fun _ hi ↦ priority_sub.mem_of_subset hUV hi (hKeep hi)

/-- Normally choose `a` over `a'`. When both are offered with `b` and without
`c`, switch to `a'`. The rejected term `b` therefore affects the choice. -/
noncomputable def switchTerm : ChoiceFunction Term := by
  classical
  refine ⟨fun Y ↦ if Y = partialMenu then {a'} else
    {x ∈ Y | (x = a' → a ∉ Y) ∧ (x = b → A ∉ doctor '' Y)}, ?_⟩
  intro Y
  split
  · subst Y
    exact Set.singleton_subset_iff.mpr (by simp [partialMenu])
  · exact fun _ hx ↦ hx.1

private theorem switch_exception : switchTerm partialMenu = {a'} := by
  classical
  exact ite_eq_left rfl

private theorem switch_normal {Y : Set Term} (hY : Y ≠ partialMenu) :
    switchTerm Y = {x ∈ Y | (x = a' → a ∉ Y) ∧ (x = b → A ∉ doctor '' Y)} := by
  classical
  exact ite_eq_right hY

/-- The switch does not affect the set of hired doctors. -/
theorem switch_roster (Y : Set Term) : doctor '' switchTerm Y = priority (doctor '' Y) := by
  by_cases hY : Y = partialMenu
  · subst Y
    rw [switch_exception]
    ext i
    change i ∈ doctor '' ({a'} : Set Term) ↔
      i ∈ doctor '' partialMenu ∧ (i = B → A ∉ doctor '' partialMenu)
    cases i <;> simp [partialMenu, doctor]
  rw [switch_normal hY]
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
    intro he
    have he' : x = b := by cases x <;> simp [doctor] at he ⊢
    exact hx.2.2 he'
  · rintro _ ⟨⟨x, hx, rfl⟩, h⟩
    cases x with
    | a => exact ⟨a, by simp [hx], rfl⟩
    | a' =>
      by_cases ha : a ∈ Y
      · exact ⟨a, by simp [ha], rfl⟩
      · exact ⟨a', by simp [hx, ha], rfl⟩
    | b => exact ⟨b, ⟨hx, by simp, fun _ ↦ h rfl⟩, rfl⟩
    | c => exact ⟨c, by simp [hx], rfl⟩

/-- Dropping the rejected `b` changes the chosen term from `a'` to `a`. -/
theorem switch_not_consistent : ¬switchTerm.Consistent := by
  intro h
  have hNe : ({a, a'} : Set Term) ≠ partialMenu := by
    intro he
    have hb : b ∈ ({a, a'} : Set Term) := he.symm ▸ (show b ∈ partialMenu by simp [partialMenu])
    simp at hb
  have he : switchTerm {a, a'} = switchTerm partialMenu :=
    h (by rw [switch_exception]; simp) (by simp [partialMenu])
  have ha : a ∈ switchTerm {a, a'} := by rw [switch_normal hNe]; simp
  rw [he, switch_exception] at ha
  simp at ha

-- Full menus contain a term of A and the unique term of C. Both priority
-- rules therefore reject b and use the same priority between A's terms.
private theorem switch_full {Y : Set Term} (hY : RepresentsFinalRoster doctor priority Y) :
    switchTerm Y = hospital Y := by
  have ha : A ∈ doctor '' Y := hY ⟨⟨a, rfl⟩, by simp⟩
  have hc : c ∈ Y := by
    obtain ⟨x, hx, he⟩ := hY (show C ∈ priority (Set.range doctor) from ⟨⟨c, rfl⟩, by simp⟩)
    cases x <;> simp_all [doctor]
  have hNe : Y ≠ partialMenu := by
    intro he
    rw [he] at hc
    simp [partialMenu] at hc
  rw [switch_normal hNe]
  ext x
  change (x ∈ Y ∧ (x = a' → a ∉ Y) ∧ (x = b → A ∉ doctor '' Y)) ↔
    x ∈ Y ∧ (x = a' → a ∉ Y) ∧ (x = b → c ∉ Y)
  simp [ha, hc]

/-- IRC holds when the smaller menu is full, despite the partial-menu violation. -/
theorem switch_full_irc : FullMenuIRC doctor priority switchTerm := by
  intro U V hU hKeep hUV
  rw [switch_full (hU.mono hUV)] at hKeep
  rw [switch_full hU, switch_full (hU.mono hUV)]
  exact hospital_consistent hKeep hUV

/-- The canonical completion is substitutable, satisfies IRC and preserves
the stable set at every ranking profile despite the original violation. -/
theorem switch_uniform :
    let D := uniformRosterCompletion doctor priority switchTerm
    switchTerm.IsCompletionOf doctor D ∧ D.Substitutable ∧ D.Consistent ∧
      PreservesRosterStability doctor switchTerm D := by
  have hFull : FullRosterContraction doctor priority switchTerm := by
    intro U V hUV hU
    rw [switch_full hU, switch_full (hU.mono hUV)]
    exact (ChoiceFunction.substitutable_iff_chernoff.mp hospital_substitutable) hUV
  exact ⟨uniformRosterCompletion_isCompletionOf switch_roster,
    uniformRosterCompletion_substitutable switch_roster priority_sub hFull,
    (uniformRosterCompletion_consistent_iff switch_roster).mpr
      ⟨fun ⦃_ _⦄ hkeep hIJ _ ↦ priority_irc hkeep hIJ, switch_full_irc⟩,
    preservesRosterStability_of_agree_on_full switch_roster priority_irc
      (fun _ hY ↦ uniformRosterCompletion_eq_of_full hY)⟩

/-! ## A change of staffing on a partial menu -/

/-- With one contract per doctor, hire only A when available. Without A,
hire B or C alone but reject both when both are available. -/
def alone : ChoiceFunction Doctor where
  toFun I := {i ∈ I | i = A ∨ ∀ j ∈ I, j = i}
  choose_subset _ _ hi := hi.1

private theorem alone_roster (Y : Set Doctor) : id '' alone Y = alone (id '' Y) := by
  simp

/-- Removing offers retains A or the sole available doctor. -/
theorem alone_substitutable : alone.Substitutable := by
  apply ChoiceFunction.substitutable_iff_chernoff.mpr
  intro U V hUV i hi
  exact ⟨hi.2, hi.1.2.imp_right fun h j hj ↦ h j (hUV hj)⟩

private theorem alone_of_mem {Y : Set Doctor} (h : A ∈ Y) : alone Y = {A} := by
  ext i
  exact ⟨fun hi ↦ hi.2.elim id (fun hs ↦ (hs A h).symm),
    fun hi ↦ ⟨(Set.mem_singleton_iff.mp hi).symm ▸ h, Or.inl hi⟩⟩

/-- All full menus hire A alone, so the hospital satisfies full-menu IRC. -/
theorem alone_full_irc : FullMenuIRC id alone alone := by
  intro U V hU _ hUV
  have hA : A ∈ id '' U := hU ⟨⟨A, rfl⟩, Or.inl rfl⟩
  have ha : A ∈ U := by simpa using hA
  rw [alone_of_mem ha, alone_of_mem (hUV ha)]

/-- The hospital itself is a substitutable completion preserving all profiles. -/
theorem alone_uniform :
    ∃ D, alone.IsCompletionOf id D ∧ D.Substitutable ∧ PreservesRosterStability id alone D :=
  ⟨alone, ChoiceFunction.isCompletionOf_refl _ _, alone_substitutable, fun _ _ h ↦ h⟩

/-- No completion can satisfy IRC. Staffing rejects both B and C together
but hires B after the rejected C is removed. -/
theorem alone_no_consistent_completion {D : ChoiceFunction Doctor}
    (hD : alone.IsCompletionOf id D) : ¬D.Consistent := by
  intro h
  have hR := staffingIRCOnRange_of_completion alone_roster hD h
  have hEmpty : alone {B, C} = ∅ := by
    ext i
    change (i ∈ ({B, C} : Set Doctor) ∧ (i = A ∨ ∀ j ∈ ({B, C} : Set Doctor), j = i)) ↔ _
    cases i <;> simp
  have he : alone {B} = alone {B, C} := hR (by rw [hEmpty]; simp)
    (by simp) (fun i _ ↦ ⟨i, rfl⟩)
  have hb : B ∈ alone {B} := ⟨Set.mem_singleton _, Or.inr fun _ hj ↦ hj⟩
  rw [he, hEmpty] at hb
  exact hb

end MathEconLibExamples.Matching.RosterIRC
