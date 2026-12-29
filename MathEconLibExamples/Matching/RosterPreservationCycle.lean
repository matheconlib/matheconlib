/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import MathEconLib.Matching.Contracts.RosterUniformPreservation
import Mathlib.Tactic.Tauto

/-!
# Why hospital IRC matters for profilewise preservation

One doctor has three acceptable terms. The hospital always hires the doctor when
represented. It chooses `a` over `b`, `b` over `c` and `c` over `a` on pairs, and `a` on
the triple. Removing the rejected `b` reverses the choice from `a` to `c`, violating
irrelevance of rejected contracts (IRC) and full-roster contraction.

For a given ranking let `h` be the doctor's favorite. Its rival is the unique term
that defeats `h` in a pair. A stable incumbent must be `h` or its rival, since otherwise
`h` blocks. The favorite is always stable. Its rival is stable exactly when the doctor
ranks that rival second, since the third term defeats the rival in a pair.

Keep every offer except that `h` is dropped whenever its rival is present. This rule
prevents `h` from displacing its rival and still allows the third term to do so if the
doctor prefers it. The resulting substitutable IRC completion gives exactly the
original stable set at this ranking.

Every nonempty menu is full. A single substitutable completion preserving all rankings
would therefore have to agree with the hospital on every nonempty menu. This contradicts
the failure of full-roster contraction, even if that completion need not satisfy IRC.
-/

@[expose] public section

namespace MathEconLibExamples.Matching.RosterPreservationCycle

open MathEconLib.Choice MathEconLib.Matching

/-- The three possible terms of the sole doctor. -/
inductive Term
  | a | b | c
  deriving DecidableEq

open Term

instance : Fintype Term where
  elems := {a, b, c}
  complete x := by cases x <;> simp

instance : Nonempty Term := ⟨a⟩

/-- All contracts belong to the same doctor. -/
def doctor (_ : Term) : Unit := ()

/-- Hire the doctor whenever represented. -/
def staff : ChoiceFunction Unit := ⟨id, fun _ ↦ Set.Subset.rfl⟩

/-- The doctor stays hired whenever still represented after a menu reduction. -/
theorem staff_substitutable : staff.Substitutable :=
  ChoiceFunction.substitutable_iff_chernoff.mpr (by intro U V _ z hz; exact hz.2)

/-- Staffing satisfies IRC because the represented doctor is always hired. -/
theorem staff_consistent : staff.Consistent :=
  by intro V U hkeep hUV; exact Set.Subset.antisymm hUV hkeep

/-- The unique other term that the hospital chooses over the given term in a pair. -/
def rival : Term → Term
  | a => c
  | b => a
  | c => b

private theorem rival_ne (x : Term) : rival x ≠ x := by cases x <;> decide

/-- Choose a sole offer, the pairwise winner from a pair, and `a` from the triple. -/
def hospital : ChoiceFunction Term where
  toFun Y := {x ∈ Y | rival x ∉ Y ∨ (x = a ∧ b ∈ Y)}
  choose_subset _ _ hx := hx.1

/-- An offered term is chosen when its rival is absent, with an additional clause
ensuring that `a` is chosen on the triple. -/
theorem mem_hospital {Y : Set Term} {x : Term} :
    x ∈ hospital Y ↔ x ∈ Y ∧ (rival x ∉ Y ∨ (x = a ∧ b ∈ Y)) := Iff.rfl

/-- The original hospital takes at most one term on any menu. -/
theorem feasible (Y : Set Term) : Set.InjOn doctor (hospital Y) := by
  intro x hx y hy _
  cases x <;> cases y <;> simp [mem_hospital, rival] at hx hy ⊢ <;> tauto

/-- Every nonempty menu leads to hiring the doctor, as required by `staff`. -/
theorem roster (Y : Set Term) : doctor '' hospital Y = staff (doctor '' Y) := by
  refine Set.Subset.antisymm (Set.image_mono (hospital.choose_subset Y)) ?_
  rintro _ ⟨x, hx, rfl⟩
  by_cases ha : a ∈ hospital Y
  · exact ⟨a, ha, rfl⟩
  by_cases hb : b ∈ hospital Y
  · exact ⟨b, hb, rfl⟩
  refine ⟨c, ?_, rfl⟩
  cases x <;> simp [mem_hospital, rival] at ha hb hx ⊢ <;> tauto

/-- From the triple the hospital chooses only `a`. -/
theorem hospital_all : hospital Set.univ = {a} := by
  ext x
  cases x <;> simp [mem_hospital, rival]

/-- From the pair left after removing `b` the hospital chooses only `c`. -/
theorem hospital_pair : hospital {a, c} = {c} := by
  ext x
  cases x <;> simp [mem_hospital, rival]

/-- The pair `{a, c}` is full, yet `a` ceases to be chosen when `b` is removed from
the triple. Hence full-roster contraction fails. -/
theorem not_fullRosterContraction : ¬FullRosterContraction doctor staff hospital := by
  intro h
  have hf : RepresentsFinalRoster doctor staff {a, c} := by
    rintro _ ⟨x, rfl⟩
    exact ⟨a, Set.mem_insert _ _, rfl⟩
  have ha : a ∈ hospital {a, c} :=
    h (Set.subset_univ _) hf ⟨by rw [hospital_all]; exact Set.mem_singleton a, Set.mem_insert _ _⟩
  simp [hospital_pair] at ha

/-- The doctor's own offers determine the entire menu. Thus own-terms independence
holds here even though full-roster contraction fails. -/
theorem own_terms : OwnTermsDetermineChoice doctor staff hospital := by
  intro U V _ _ x y hx hy hxy he
  have hUV : U = V := by simpa [doctor] using he
  subst V
  exact feasible U hx hy hxy

/-- The hospital violates IRC. Otherwise own-terms independence would imply
full-roster contraction, contradicted by deleting the rejected offer `b`. -/
theorem not_consistent : ¬hospital.Consistent := by
  intro h
  exact not_fullRosterContraction
    ((fullRosterContraction_iff_ownTermsDetermineChoice roster (fun Y _ ↦ feasible Y) h).mpr
      own_terms)

/-- Keep all terms other than `h`, and keep `h` exactly when offered without its
rival. In the preservation argument `h` is the doctor's favorite. -/
def completion (h : Term) : ChoiceFunction Term where
  toFun Y := {x ∈ Y | x = h → rival h ∉ Y}
  choose_subset _ _ hx := hx.1

private theorem mem_completion {h x : Term} {Y : Set Term} :
    x ∈ completion h Y ↔ x ∈ Y ∧ (x = h → rival h ∉ Y) := Iff.rfl

/-- For each `h`, whenever the completed choice has at most one term, it coincides
with the hospital's choice. In particular, the two rules agree on the pair consisting
of `h` and its rival. -/
theorem isCompletion (h : Term) : hospital.IsCompletionOf doctor (completion h) := by
  intro Y
  -- The third term is always retained. Beside either other term this gives two offers.
  by_cases hTwo : rival (rival h) ∈ Y ∧ (rival h ∈ Y ∨ h ∈ Y)
  · right
    have hne : rival (rival h) ≠ h := by cases h <;> decide
    refine ⟨rival (rival h), ⟨hTwo.1, fun he ↦ (hne he).elim⟩, ?_⟩
    by_cases hm : rival h ∈ Y
    · exact ⟨rival h, ⟨hm, fun he ↦ (rival_ne h he).elim⟩, rival_ne _, rfl⟩
    · exact ⟨h, ⟨hTwo.2.resolve_left hm, fun _ ↦ hm⟩, hne, rfl⟩
  · left
    ext x
    cases h <;> cases x <;> simp [mem_completion, mem_hospital, rival] at hTwo ⊢ <;> tauto

/-- A chosen term stays chosen whenever the menu shrinks around it. In particular,
removing offers cannot introduce the rival of `h`. -/
theorem substitutable (h : Term) : (completion h).Substitutable := by
  apply ChoiceFunction.substitutable_iff_chernoff.mpr
  intro U V hUV x hx
  exact ⟨hx.2, fun he hm ↦ hx.1.2 he (hUV hm)⟩

/-- Removing rejected offers leaves the choice unchanged. The only possible
rejection is `h`, and the rival responsible for it is retained. -/
theorem consistent (h : Term) : (completion h).Consistent := by
  intro V U hKeep hUV
  have keep (hm : rival h ∈ V) : rival h ∈ U :=
    hKeep (show rival h ∈ completion h V from ⟨hm, fun he ↦ (rival_ne h he).elim⟩)
  apply Set.Subset.antisymm
  · intro x hx
    exact ⟨hUV hx.1, fun he hm ↦ hx.2 he (keep hm)⟩
  · intro x hx
    exact ⟨hKeep hx, fun he hm ↦ hx.2 he (hUV hm)⟩

private def term (x : Term) : {t : Term // doctor t = ()} := ⟨x, rfl⟩

private theorem rival_of_third {z h : Term} (hne : z ≠ h) (hm : z ≠ rival h) :
    rival z = h := by
  cases z <;> cases h <;> simp [rival] at hne hm ⊢

-- At a stable assignment the incumbent is either the doctor's favorite
-- or the unique rival that can defeat it on a pair.
private theorem preserves (p : ∀ i, LinearOrder {x : Term // doctor x = i})
    {h : Term} {A : Set Term} :
    letI := p
    (∀ x, term x ≤ term h) → (rosterMarket doctor hospital).Stable A →
      (rosterMarket doctor (completion h)).Stable A := by
  let _ := p
  intro hTop hA
  have hInj : Set.InjOn doctor A :=
    hA.manyToOneFeasible _ (rosterMarket_sellersUnitDemand doctor hospital)
  have hInc : h ∈ A ∨ rival h ∈ A := by
    by_cases hm : rival h ∈ A
    · exact Or.inr hm
    left
    apply (rosterMarket doctor hospital).not_blocking_singleton hA
    · exact mem_hospital.mpr ⟨Set.mem_insert _ _, Or.inl
        (fun hr ↦ hm ((Set.mem_insert_iff.mp hr).resolve_left (rival_ne h)))⟩
    · exact (mem_rosterMarket_choiceS_iff doctor hospital).mpr
        ⟨Set.mem_insert _ _, rfl, fun y _ _ ↦ hTop y⟩
  refine ⟨⟨?_, hA.1.2⟩, ?_⟩
  · intro b
    change completion h A = _
    rw [(isCompletion h).eq_of_injOn_menu hInj]
    exact hA.1.1 b
  rintro Z ⟨⟨z, hz⟩, hdisj, hB, hS⟩
  have hzA := Set.disjoint_left.mp hdisj hz
  rcases hInc with hh | hm
  · have hzS : z ∈ (rosterMarket doctor (completion h)).choiceS () (A ∪ Z) :=
      hS () ⟨hz, rfl⟩
    obtain ⟨_, _, hmax⟩ := (mem_rosterMarket_choiceS_iff doctor (completion h)).mp hzS
    have he : term z = term h := le_antisymm (hTop z) (hmax h (Or.inl hh) rfl)
    exact hzA ((show z = h from congrArg Subtype.val he).symm ▸ hh)
  · -- The rival is incumbent. The only new term chosen is the third one.
    have hn : h ∉ A ∪ Z := by
      rintro (hh | hh)
      · exact rival_ne h (hInj hm hh rfl)
      · have hhD : h ∈ completion h (A ∪ Z) := hB () ⟨hh, rfl⟩
        exact hhD.2 rfl (Or.inl hm)
    apply hA.2 Z
    refine ⟨⟨z, hz⟩, hdisj, ?_, hS⟩
    intro b x hx
    have hxZ : x ∈ Z := hx.1
    have hxH : x ≠ h := fun he ↦ hn (Or.inr (he ▸ hxZ))
    have hxM : x ≠ rival h := fun he ↦ Set.disjoint_left.mp hdisj hxZ (he.symm ▸ hm)
    exact mem_hospital.mpr ⟨Or.inr hxZ, Or.inl (by rw [rival_of_third hxH hxM]; exact hn)⟩

/-- For each ranking, the rule constructed from its favorite is a substitutable IRC
completion with exactly the original stable set. -/
theorem exists_exact (p : ∀ i, LinearOrder {x : Term // doctor x = i}) :
    letI := p
    ∃ D : ChoiceFunction Term, hospital.IsCompletionOf doctor D ∧ D.Substitutable ∧
      D.Consistent ∧ ∀ A, (rosterMarket doctor hospital).Stable A ↔
        (rosterMarket doctor D).Stable A := by
  let _ := p
  obtain ⟨h, hTop⟩ := Finite.exists_max term
  exact ⟨completion h, isCompletion h, substitutable h, consistent h,
    fun A ↦ ⟨preserves p (h := h) (A := A) hTop,
      rosterMarket_stable_of_substitutable_completion (isCompletion h) (substitutable h)⟩⟩

/-- The exact completion at each profile witnesses profilewise preservation. -/
theorem profilewise : HasProfilewiseRosterPreservation doctor hospital := by
  intro p
  obtain ⟨D, hComp, hD, -, hExact⟩ := exists_exact p
  exact ⟨D, hComp, hD, fun A ↦ (hExact A).mp⟩

/-- No single substitutable completion preserves every original stable assignment
at every ranking, even if the completion is allowed to violate IRC. -/
theorem no_uniform : ¬ ∃ D : ChoiceFunction Term, hospital.IsCompletionOf doctor D ∧
    D.Substitutable ∧ PreservesRosterStability doctor hospital D := by
  rintro ⟨D, hComp, hD, hPres⟩
  have hAgree := (preservesRosterStability_iff_agree_on_full roster
    (fun Y _ ↦ feasible Y) staff_consistent hComp hD).mp hPres
  exact not_fullRosterContraction (fullRosterContraction_of_agreeing_substitutable hD hAgree)

end MathEconLibExamples.Matching.RosterPreservationCycle
