/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import MathEconLib.Matching.Contracts.UniformPreservation
import Mathlib.Tactic.Tauto

/-!
# A preserving completion can drop a doctor on a partial menu

Doctor A has terms `a` and `a'`. Doctors B and C have terms `b` and `c`, respectively.
The hospital hires A whenever possible and gives `a` priority over `a'`. Independently,
it hires C if available and B otherwise. With all contracts available it hires A and C.

A menu covers the chosen doctors if it contains offers to both A and C. On any
other menu the canonical completion takes every term of each selected doctor.
Change just its choice on `{a, a', b}` by dropping `b`. Retaining both terms of A
permits this change under the definition of completion. The only larger menu includes
`c`, so the hospital already rejects `b` there. The modified rule is substitutable
and satisfies irrelevance of rejected contracts (IRC).

Both completions agree with the hospital on all covering menus and therefore give exactly
the original stable set at every ranking. On the exceptional menu, the modified rule
hires strictly fewer doctors. Thus the inclusion in
`mem_chosenDoctors_of_mem_substitutable_completion` can be strict even for a uniformly
preserving IRC completion.
-/

@[expose] public section

namespace MathEconLibExamples.Matching.PartialMenu

open MathEconLib.Choice MathEconLib.Matching

/-- A can work under two different terms. B and C each have one available term. -/
inductive Term
  | a | a' | b | c
  deriving DecidableEq

/-- A has a separate position. B and C compete for the other position. -/
inductive Doctor
  | A | B | C
  deriving DecidableEq

open Term Doctor

/-- Each contract specifies the doctor who would sign it. -/
def doctor : Term → Doctor
  | a | a' => A
  | b => B
  | c => C

/-- Hire every represented doctor except B when C is available. -/
def staff : ChoiceFunction Doctor where
  toFun I := {i ∈ I | i = B → C ∉ I}
  choose_subset _ _ hi := hi.1

/-- Removing other doctors never displaces a doctor who was hired. -/
theorem staff_substitutable : staff.Substitutable := by
  apply ChoiceFunction.substitutable_iff_chernoff.mpr
  intro U V hUV i hi
  exact ⟨hi.2, fun hb hc ↦ hi.1.2 hb (hUV hc)⟩

/-- If B is rejected, C must remain available after deleting rejected doctors. -/
theorem staff_consistent : staff.Consistent := by
  intro V U hKeep hUV
  apply Set.Subset.antisymm
  · intro i hi
    exact ⟨hUV hi.1, fun hb hc ↦ hi.2 hb (hKeep ⟨hc, by simp⟩)⟩
  · exact fun _ hi ↦ staff_substitutable.mem_of_subset hUV hi (hKeep hi)

/-- The hospital gives priority to `a` over `a'` and to `c` over `b`. -/
def hospital : ChoiceFunction Term where
  toFun Y := {x ∈ Y | (x = a' → a ∉ Y) ∧ (x = b → c ∉ Y)}
  choose_subset _ _ hx := hx.1

private theorem mem_hospital {Y : Set Term} {x : Term} :
    x ∈ hospital Y ↔ x ∈ Y ∧ (x = a' → a ∉ Y) ∧ (x = b → c ∉ Y) := Iff.rfl

/-- The hospital always chooses at most one term of A. -/
theorem feasible (Y : Set Term) : Set.InjOn doctor (hospital Y) := by
  intro x hx y hy he
  cases x <;> cases y <;> simp [mem_hospital, doctor] at hx hy he ⊢ <;> tauto

private theorem mem_c_iff {Y : Set Term} : C ∈ doctor '' Y ↔ c ∈ Y := by
  constructor
  · rintro ⟨x, hx, he⟩
    cases x <;> simp_all [doctor]
  · exact fun h ↦ ⟨c, h, rfl⟩

/-- On every menu, projecting the chosen contracts to doctors gives the staffing choice. -/
theorem hiring (Y : Set Term) : doctor '' hospital Y = staff (doctor '' Y) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
    intro he hc
    have he' : x = b := by cases x <;> simp [doctor] at he ⊢
    exact hx.2.2 he' (mem_c_iff.mp hc)
  · rintro _ ⟨⟨x, hx, rfl⟩, h⟩
    cases x with
    | a => exact ⟨a, by simp [mem_hospital, hx], rfl⟩
    | a' =>
      by_cases ha : a ∈ Y
      · exact ⟨a, by simp [mem_hospital, ha], rfl⟩
      · exact ⟨a', by simp [mem_hospital, hx, ha], rfl⟩
    | b =>
      have hc : c ∉ Y := fun hc ↦ h rfl (mem_c_iff.mpr hc)
      exact ⟨b, by simp [mem_hospital, hx, hc], rfl⟩
    | c => exact ⟨c, by simp [mem_hospital, hx], rfl⟩

/-- The two priority comparisons make the hospital's choice substitutable. -/
theorem hospital_substitutable : hospital.Substitutable := by
  apply ChoiceFunction.substitutable_iff_chernoff.mpr
  intro U V hUV x hx
  exact ⟨hx.2, fun he ha ↦ hx.1.2.1 he (hUV ha), fun he hc ↦ hx.1.2.2 he (hUV hc)⟩

/-- Deleting rejected terms cannot remove either priority winner. -/
theorem hospital_consistent : hospital.Consistent := by
  intro V U hKeep hUV
  apply Set.Subset.antisymm
  · intro x hx
    exact ⟨hUV hx.1, fun he ha ↦ hx.2.1 he (hKeep (by simp [mem_hospital, ha])),
      fun he hc ↦ hx.2.2 he (hKeep (by simp [mem_hospital, hc]))⟩
  · exact fun _ hx ↦ hospital_substitutable.mem_of_subset hUV hx (hKeep hx)

/-- Keep both terms of A when C is absent. Reject B whenever C is present or A
offers both terms. -/
def other : ChoiceFunction Term where
  toFun Y := {x ∈ Y | (x = a' → a ∈ Y → c ∉ Y) ∧
    (x = b → c ∉ Y ∧ (a ∈ Y → a' ∉ Y))}
  choose_subset _ _ hx := hx.1

private theorem mem_other {Y : Set Term} {x : Term} :
    x ∈ other Y ↔ x ∈ Y ∧ (x = a' → a ∈ Y → c ∉ Y) ∧
      (x = b → c ∉ Y ∧ (a ∈ Y → a' ∉ Y)) := Iff.rfl

/-- Whenever the modified rule differs from the hospital, it takes both terms of A. -/
theorem isCompletion : hospital.IsCompletionOf doctor other := by
  intro Y
  by_cases h : a ∈ Y ∧ a' ∈ Y ∧ c ∉ Y
  · right
    exact ⟨a, by simp [mem_other, h.1], a', by simp [mem_other, h.2.1, h.2.2], by decide, rfl⟩
  · left
    ext x
    cases x <;> simp [mem_other, mem_hospital] <;> tauto

/-- Removing offers never creates a new reason to reject a retained term. -/
theorem substitutable : other.Substitutable := by
  apply ChoiceFunction.substitutable_iff_chernoff.mpr
  intro U V hUV x hx
  exact ⟨hx.2, fun he ha hc ↦ hx.1.2.1 he (hUV ha) (hUV hc),
    fun he ↦ ⟨fun hc ↦ (hx.1.2.2 he).1 (hUV hc),
      fun ha ha' ↦ (hx.1.2.2 he).2 (hUV ha) (hUV ha')⟩⟩

/-- Rejection of B persists after removing rejected terms. Either C remains or
both of A's terms remain. Rejection of the alternative term of A also persists. -/
theorem consistent : other.Consistent := by
  intro V U hKeep hUV
  have keepA (ha : a ∈ V) : a ∈ U := hKeep (by simp [mem_other, ha])
  have keepC (hc : c ∈ V) : c ∈ U := hKeep (by simp [mem_other, hc])
  apply Set.Subset.antisymm
  · intro x hx
    refine ⟨hUV hx.1, fun he ha hc ↦ hx.2.1 he (keepA ha) (keepC hc), ?_⟩
    intro he
    have hc : c ∉ V := fun hc ↦ (hx.2.2 he).1 (keepC hc)
    exact ⟨hc, fun ha ha' ↦
      (hx.2.2 he).2 (keepA ha) (hKeep (by simp [mem_other, ha', hc]))⟩
  · exact fun _ hx ↦ substitutable.mem_of_subset hUV hx (hKeep hx)

/-- The set of doctors hired when every contract is available. -/
theorem chosen_doctors : staff (Set.range doctor) = {A, C} := by
  have hr : Set.range doctor = Set.univ := by
    ext i
    simp only [Set.mem_range, Set.mem_univ, iff_true]
    cases i with
    | A => exact ⟨a, rfl⟩
    | B => exact ⟨b, rfl⟩
    | C => exact ⟨c, rfl⟩
  rw [hr]
  ext i
  change (i ∈ (Set.univ : Set Doctor) ∧ (i = B → C ∉ (Set.univ : Set Doctor))) ↔ _
  cases i <;> simp

private theorem c_mem_of_covers {Y : Set Term} (hY : Covers doctor (staff (Set.range doctor)) Y) :
    c ∈ Y := by
  apply mem_c_iff.mp
  exact hY (show C ∈ staff (Set.range doctor) by rw [chosen_doctors]; simp)

/-- C is present on every covering menu, so the modified rule agrees with the hospital there. -/
theorem agree (Y : Set Term) (hY : Covers doctor (staff (Set.range doctor)) Y) :
    other Y = hospital Y := by
  have hc := c_mem_of_covers hY
  ext x
  cases x <;> simp [mem_other, mem_hospital, hc]

/-- One and the same modified rule preserves both possible rankings of A's terms. -/
theorem preserves : PreservesStabilityForAllProfiles doctor hospital other :=
  preservesStabilityForAllProfiles_of_agree_on_covers hiring staff_consistent agree

/-- Both completions reproduce the hospital's entire stable set at every profile. -/
theorem stable_iff (p : ∀ i, LinearOrder {x : Term // doctor x = i}) (Y : Set Term) :
    letI := p
    ((singleHospitalMarket doctor other).Stable Y ↔
      (singleHospitalMarket doctor hospital).Stable Y) ∧
    ((singleHospitalMarket doctor (uniformCompletion doctor staff hospital)).Stable Y ↔
      (singleHospitalMarket doctor hospital).Stable Y) := by
  let _ := p
  exact ⟨(preserves.stable_iff isCompletion substitutable).symm,
    singleHospitalMarket_stable_uniformCompletion_iff hiring staff_consistent⟩

/-- The canonical rule is the greatest uniformly preserving substitutable completion
for this hospital. -/
theorem greatest :
    IsGreatest {D | hospital.IsCompletionOf doctor D ∧ D.Substitutable ∧
        PreservesStabilityForAllProfiles doctor hospital D}
      (uniformCompletion doctor staff hospital) :=
  isGreatest_uniformCompletion hiring (feasibleOnPairMenus_of_covers (fun Y _ ↦ feasible Y))
    staff_substitutable staff_consistent
    (substitutableOn_covers_of_agreeing_substitutable hospital_substitutable (fun _ _ ↦ rfl))

/-- The canonical completion is also consistent. Its competitors in the greatestness
statement are allowed to violate IRC. -/
theorem canonical_consistent : (uniformCompletion doctor staff hospital).Consistent :=
  uniformCompletion_consistent hiring hospital_consistent

/-- The modified rule is bounded pointwise by the greatest preserving completion. -/
theorem other_le_canonical : other ≤ uniformCompletion doctor staff hospital :=
  greatest.2 ⟨isCompletion, substitutable, preserves⟩

/-- The only menu on which the two completions differ. -/
def partialMenu : Set Term := {a, a', b}

/-- The exceptional menu omits doctor C. -/
theorem not_covers : ¬Covers doctor (staff (Set.range doctor)) partialMenu := by
  intro h
  have hc := c_mem_of_covers h
  simp [partialMenu] at hc

/-- The original hospital hires A at term `a` and hires B. -/
theorem hospital_partial : hospital partialMenu = {a, b} := by
  ext x
  cases x <;> simp [mem_hospital, partialMenu]

/-- The canonical rule keeps all three terms, including B's contract. -/
theorem canonical_partial :
    uniformCompletion doctor staff hospital partialMenu = partialMenu := by
  rw [uniformCompletion_eq_of_not_covers not_covers]
  refine Set.Subset.antisymm (fun _ hx ↦ hx.1) ?_
  intro x hx
  refine ⟨hx, Set.mem_image_of_mem doctor hx, fun _ hc ↦ ?_⟩
  have hc' := mem_c_iff.mp hc
  simp [partialMenu] at hc'

/-- The modified rule takes both terms of doctor A and omits doctor B. -/
theorem other_partial : other partialMenu = {a, a'} := by
  ext x
  cases x <;> simp [mem_other, partialMenu]

/-- On every other menu the modified and canonical completions agree. -/
theorem eq_of_ne_partialMenu {Y : Set Term} (hY : Y ≠ partialMenu) :
    other Y = uniformCompletion doctor staff hospital Y := by
  by_cases hf : Covers doctor (staff (Set.range doctor)) Y
  · exact (agree Y hf).trans (uniformCompletion_eq_of_covers hf).symm
  refine Set.Subset.antisymm (other_le_canonical Y) ?_
  rw [uniformCompletion_eq_of_not_covers hf]
  rintro x ⟨hx, hs⟩
  refine ⟨hx, ?_, ?_⟩
  · intro _ ha hc
    apply hf
    unfold Covers
    rw [chosen_doctors]
    exact Set.insert_subset ⟨a, ha, rfl⟩ (Set.singleton_subset_iff.mpr ⟨c, hc, rfl⟩)
  · intro hb
    subst x
    have hc : c ∉ Y := fun hc ↦ hs.2 rfl (mem_c_iff.mpr hc)
    refine ⟨hc, fun ha ha' ↦ hY ?_⟩
    ext t
    cases t <;> simp [partialMenu, ha, ha', hx, hc]

/-- Even a substitutable IRC completion preserving every stable assignment can
hire strictly fewer doctors on a partial menu than the original hospital does. -/
theorem hired_ssubset :
    doctor '' other partialMenu ⊂ doctor '' hospital partialMenu := by
  rw [other_partial, hospital_partial]
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    have he : doctor x = A := by
      rcases Set.mem_insert_iff.mp hx with rfl | h
      · rfl
      · exact congrArg doctor (Set.mem_singleton_iff.mp h)
    exact ⟨a, Set.mem_insert _ _, he.symm⟩
  · intro h
    obtain ⟨x, hx, he⟩ := h (show B ∈ doctor '' ({a, b} : Set Term) from
      ⟨b, by simp, rfl⟩)
    cases x <;> simp [doctor] at hx he

/-- Greatestness allows strict inequality between uniformly preserving completions. -/
theorem other_lt_canonical : other < uniformCompletion doctor staff hospital := by
  refine lt_of_le_of_ne other_le_canonical ?_
  intro he
  have hb : b ∈ other partialMenu := by
    rw [he, canonical_partial]
    simp [partialMenu]
  simp [other_partial] at hb

end MathEconLibExamples.Matching.PartialMenu
