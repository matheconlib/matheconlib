/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.SocialChoice.Arrow
public import Mathlib.Data.List.Nodup

/-!
# Serial dictatorship on complete preference profiles

For a finite electorate and at least three alternatives, strong Pareto and IIA force
a fixed priority ordering of all voters, with a fixed
complete social preference resolving unanimous indifference. That terminal preference
is society's ranking at the all-indifferent profile. If the rule also preserves
unanimous indifference, each pair is decided by the first voter who is not indifferent,
and society is indifferent if all voters are. Both statements are equivalences.
-/

@[expose] public section
namespace MathEconLib.SocialChoice
open MathEconLib.Preferences
universe u v
variable {N : Type u} {X : Type v}

/-- Weak unanimity with at least one strict voter yields a strict social comparison. -/
def IsStrongPareto (F : SocialWelfareFunction (Set.univ : Set (Profile N fun _ => X))) : Prop :=
  ∀ (P : {P // P ∈ (Set.univ : Set (Profile N fun _ => X))}) (x y : X),
    (∀ i, x ≼[P.1 i] y) → (∃ i, x ≺[P.1 i] y) → x ≺[F P] y

/-- Society is indifferent whenever every voter is indifferent. -/
def PreservesUnanimousIndifference
    (F : SocialWelfareFunction (Set.univ : Set (Profile N fun _ => X))) : Prop :=
  ∀ (P : {P // P ∈ (Set.univ : Set (Profile N fun _ => X))}) (x y : X),
    (∀ i, x ~[P.1 i] y) → x ~[F P] y

/-- Lexicographic weak comparison: the first nonindifferent voter decides. -/
def serialLE : List N → Profile N (fun _ => X) → X → X → Prop
  | [], _, _, _ => True
  | i :: l, P, x, y => x ≺[P i] y ∨ (x ~[P i] y ∧ serialLE l P x y)

/-- Lexicographic comparison with a fixed complete preference resolving universal ties. -/
def serialLEWith (R : CompletePreference X) : List N → Profile N (fun _ => X) → X → X → Prop
  | [], _, x, y => x ≼[R] y
  | i :: l, P, x, y => x ≺[P i] y ∨ (x ~[P i] y ∧ serialLEWith R l P x y)

/-- A priority ordering of all voters with a fixed terminal social tie break. -/
def IsSeriallyDictatorialWithTieBreak
    (F : SocialWelfareFunction (Set.univ : Set (Profile N fun _ => X))) : Prop :=
  ∃ (R : CompletePreference X) (l : List N), l.Nodup ∧ (∀ i, i ∈ l) ∧
    ∀ P x y, x ≼[F P] y ↔ serialLEWith R l P.1 x y

/-- A fixed list of all voters, without repetitions, determines every social comparison. -/
def IsSeriallyDictatorial
    (F : SocialWelfareFunction (Set.univ : Set (Profile N fun _ => X))) : Prop :=
  ∃ l : List N, l.Nodup ∧ (∀ i, i ∈ l) ∧
    ∀ P x y, x ≼[F P] y ↔ serialLE l P.1 x y

private def indifferentPreference : CompletePreference X :=
  CompletePreference.ofUtility fun _ => (0 : ℕ)

open Classical in
private noncomputable def insertIndifferent (i : N)
    (P : Profile {j : N // j ≠ i} fun _ => X) : Profile N fun _ => X :=
  fun j => if h : j = i then indifferentPreference else P ⟨j, h⟩

/-- Every voter is indifferent between every pair of alternatives. -/
def allIndifferentProfile : Profile N fun _ => X :=
  fun _ => CompletePreference.ofUtility fun _ => (0 : ℕ)

private noncomputable def residual
    (F : SocialWelfareFunction (Set.univ : Set (Profile N fun _ => X))) (i : N) :
    SocialWelfareFunction (Set.univ : Set (Profile {j : N // j ≠ i} fun _ => X)) :=
  fun P => F ⟨insertIndifferent i P.1, Set.mem_univ _⟩

private theorem residual_iia
    {F : SocialWelfareFunction (Set.univ : Set (Profile N fun _ => X))}
    (h : IsIIA F) (i : N) : IsIIA (residual F i) := by
  classical
  intro P Q x y hPQ
  apply h
  intro j
  by_cases hj : j = i
  · simp [insertIndifferent, hj]
  · simpa [insertIndifferent, hj] using hPQ ⟨j, hj⟩

private theorem residual_strongPareto
    {F : SocialWelfareFunction (Set.univ : Set (Profile N fun _ => X))}
    (h : IsStrongPareto F) (i : N) : IsStrongPareto (residual F i) := by
  classical
  intro P x y hweak hstrict
  apply h
  · intro j
    by_cases hj : j = i
    · simp [insertIndifferent, hj, indifferentPreference]
    · simpa [insertIndifferent, hj] using hweak ⟨j, hj⟩
  · obtain ⟨j, hj⟩ := hstrict
    exact ⟨j.1, by simpa [insertIndifferent, j.2] using hj⟩

private theorem residual_indifference
    {F : SocialWelfareFunction (Set.univ : Set (Profile N fun _ => X))}
    (h : PreservesUnanimousIndifference F) (i : N) :
    PreservesUnanimousIndifference (residual F i) := by
  classical
  intro P x y hP
  apply h
  intro j
  by_cases hj : j = i
  · simp [insertIndifferent, hj, indifferentPreference, AntisymmRel]
  · simpa [insertIndifferent, hj] using hP ⟨j, hj⟩

private theorem residual_comparison
    {F : SocialWelfareFunction (Set.univ : Set (Profile N fun _ => X))}
    (hIIA : IsIIA F) (i : N) (P : {P // P ∈ (Set.univ : Set (Profile N fun _ => X))})
    {x y : X} (hi : x ~[P.1 i] y) :
    x ≼[F P] y ↔ x ≼[residual F i ⟨fun j => P.1 j.1, Set.mem_univ _⟩] y := by
  classical
  apply hIIA
  intro j
  by_cases hj : j = i
  · subst j
    simp [insertIndifferent, indifferentPreference, hi.1, hi.2]
  · simp [insertIndifferent, hj]

private theorem serialLE_map {M : Type*} (f : M → N) (l : List M)
    (P : Profile N fun _ => X) (x y : X) :
    serialLE (l.map f) P x y ↔ serialLE l (fun j => P (f j)) x y := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons, serialLE, ih]

private theorem serialLEWith_map {M : Type*} (R : CompletePreference X)
    (f : M → N) (l : List M) (P : Profile N fun _ => X) (x y : X) :
    serialLEWith R (l.map f) P x y ↔ serialLEWith R l (fun j => P (f j)) x y := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons, serialLEWith, ih]

private theorem serialLEWith_allIndifferent (R : CompletePreference X) (l : List N)
    (x y : X) : serialLEWith R l allIndifferentProfile x y ↔ x ≼[R] y := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simpa [serialLEWith, allIndifferentProfile, indifferentPreference, Preference.lt,
      AntisymmRel] using ih

private theorem serialLEWith_eq_serialLE (R : CompletePreference X)
    (hR : ∀ x y : X, x ≼[R] y) (l : List N) (P : Profile N fun _ => X) (x y : X) :
    serialLEWith R l P x y ↔ serialLE l P x y := by
  induction l with
  | nil => exact iff_of_true (hR x y) trivial
  | cons i l ih => simp only [serialLEWith, serialLE, ih]

/-- Strong Pareto implies the usual strict-unanimity Pareto condition when voters exist. -/
theorem IsStrongPareto.isPareto [Nonempty N]
    {F : SocialWelfareFunction (Set.univ : Set (Profile N fun _ => X))}
    (h : IsStrongPareto F) : IsPareto F := by
  intro P x y hP
  exact h P y x (fun i => (hP i).1) ⟨Classical.choice inferInstance, hP _⟩

private theorem serial_with_exists_of_card {a b c : X}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∀ n : ℕ, ∀ (M : Type u) [Fintype M], Fintype.card M = n →
      ∀ F : SocialWelfareFunction (Set.univ : Set (Profile M fun _ => X)),
      IsStrongPareto F → IsIIA F →
      IsSeriallyDictatorialWithTieBreak F := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M _ hcard F hStrong hIIA
    by_cases hM : Nonempty M
    · let := hM
      obtain ⟨i, hi⟩ := isDictatorial_of_isPareto_of_isIIA_univ hab hac hbc
        hStrong.isPareto hIIA
      have hlt : Fintype.card {j : M // j ≠ i} < n := by
        rw [← hcard]
        exact Fintype.card_subtype_lt (x := i) (by simp)
      obtain ⟨R, l, hnodup, hmem, hserial⟩ :=
        ih _ hlt {j : M // j ≠ i} rfl (residual F i)
          (residual_strongPareto hStrong i) (residual_iia hIIA i)
      refine ⟨R, i :: l.map Subtype.val, ?_, ?_, ?_⟩
      · exact List.nodup_cons.2 ⟨by
          simp only [List.mem_map]
          rintro ⟨j, _, hj⟩
          exact j.2 hj, hnodup.map Subtype.val_injective⟩
      · intro j
        by_cases hj : j = i
        · simp [hj]
        · exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨⟨j, hj⟩, hmem _, rfl⟩)
      · intro P x y
        change x ≼[F P] y ↔ x ≺[P.1 i] y ∨
          (x ~[P.1 i] y ∧ serialLEWith R (l.map Subtype.val) P.1 x y)
        rcases (P.1 i).total x y with hxy | hyx
        · by_cases hyx : y ≼[P.1 i] x
          · have ht : x ~[P.1 i] y := ⟨hxy, hyx⟩
            rw [residual_comparison hIIA i P ht, hserial, serialLEWith_map]
            simp [Preference.lt, ht, hyx]
          · have hs : x ≺[P.1 i] y := ⟨hxy, hyx⟩
            exact iff_of_true (hi P x y hs).1 (Or.inl hs)
        · by_cases hxy : x ≼[P.1 i] y
          · have ht : x ~[P.1 i] y := ⟨hxy, hyx⟩
            rw [residual_comparison hIIA i P ht, hserial, serialLEWith_map]
            simp [Preference.lt, ht, hyx]
          · have hs : y ≺[P.1 i] x := ⟨hyx, hxy⟩
            exact iff_of_false (hi P y x hs).2 (by
              rintro (hs' | ⟨ht, _⟩)
              · exact hxy hs'.1
              · exact hxy ht.1)
    · let : IsEmpty M := ⟨fun i => hM ⟨i⟩⟩
      let Q : {P // P ∈ (Set.univ : Set (Profile M fun _ => X))} :=
        ⟨allIndifferentProfile, Set.mem_univ _⟩
      refine ⟨F Q, [], List.nodup_nil, fun i => isEmptyElim i, ?_⟩
      intro P x y
      exact hIIA P Q y x fun i => isEmptyElim i

/-- Strong Pareto and IIA give a fixed priority ordering with a terminal tie break. -/
theorem isSeriallyDictatorialWithTieBreak_of_isStrongPareto_of_isIIA [Finite N]
    {F : SocialWelfareFunction (Set.univ : Set (Profile N fun _ => X))}
    {a b c : X} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hStrong : IsStrongPareto F) (hIIA : IsIIA F) :
    IsSeriallyDictatorialWithTieBreak F := by
  let := Fintype.ofFinite N
  exact serial_with_exists_of_card hab hac hbc _ N rfl F hStrong hIIA

/-- The terminal preference in any serial representation equals society's preference
at the all-indifferent profile. -/
theorem serial_tieBreak_eq_allIndifferent
    {F : SocialWelfareFunction (Set.univ : Set (Profile N fun _ => X))}
    {R : CompletePreference X} {l : List N}
    (h : ∀ P x y, x ≼[F P] y ↔ serialLEWith R l P.1 x y) :
    R = F ⟨allIndifferentProfile, Set.mem_univ _⟩ := by
  apply CompletePreference.ext
  intro x y
  exact ((h ⟨allIndifferentProfile, Set.mem_univ _⟩ x y).trans
    (serialLEWith_allIndifferent R l x y)).symm

/-- Strong Pareto, unanimous indifference, and IIA characterize a fixed priority ordering
on the full weak domain. This direction also covers an empty electorate. -/
theorem isSeriallyDictatorial_of_isStrongPareto_of_indifference_of_isIIA [Finite N]
    {F : SocialWelfareFunction (Set.univ : Set (Profile N fun _ => X))}
    {a b c : X} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hStrong : IsStrongPareto F) (hTie : PreservesUnanimousIndifference F)
    (hIIA : IsIIA F) : IsSeriallyDictatorial F := by
  obtain ⟨R, l, hnodup, hmem, hl⟩ :=
    isSeriallyDictatorialWithTieBreak_of_isStrongPareto_of_isIIA hab hac hbc hStrong hIIA
  have hR : ∀ x y : X, x ≼[R] y := by
    intro x y
    rw [serial_tieBreak_eq_allIndifferent hl]
    exact (hTie ⟨allIndifferentProfile, Set.mem_univ _⟩ x y
      (fun i => by simp [allIndifferentProfile, AntisymmRel])).1
  exact ⟨l, hnodup, hmem, fun P x y =>
    (hl P x y).trans (serialLEWith_eq_serialLE R hR l P.1 x y)⟩

private theorem serialLE_of_forall_le (l : List N) (P : Profile N fun _ => X)
    {x y : X} (h : ∀ i ∈ l, x ≼[P i] y) : serialLE l P x y := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    by_cases hrev : y ≼[P i] x
    · exact Or.inr ⟨⟨h i (by simp), hrev⟩, ih (fun j hj => h j (by simp [hj]))⟩
    · exact Or.inl ⟨h i (by simp), hrev⟩

private theorem not_serialLE_reverse (l : List N) (P : Profile N fun _ => X)
    {x y : X} (h : ∀ i ∈ l, x ≼[P i] y)
    (hs : ∃ i ∈ l, x ≺[P i] y) : ¬ serialLE l P y x := by
  induction l with
  | nil => simp at hs
  | cons i l ih =>
    rintro (hi | ⟨hi, hl⟩)
    · exact hi.2 (h i (by simp))
    · apply ih (fun j hj => h j (by simp [hj])) ?_ hl
      obtain ⟨j, hj, hjs⟩ := hs
      rcases List.mem_cons.1 hj with rfl | hj
      · exact (hjs.2 hi.1).elim
      · exact ⟨j, hj, hjs⟩

private theorem serialLE_congr (l : List N) (P Q : Profile N fun _ => X)
    {x y : X} (h : ∀ i, (x ≼[P i] y ↔ x ≼[Q i] y) ∧
      (y ≼[P i] x ↔ y ≼[Q i] x)) : serialLE l P x y ↔ serialLE l Q x y := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [serialLE, Preference.lt, AntisymmRel, (h i).1, (h i).2, ih]

/-- Every serial dictatorship is strongly Pareto. -/
theorem IsSeriallyDictatorial.isStrongPareto
    {F : SocialWelfareFunction (Set.univ : Set (Profile N fun _ => X))}
    (h : IsSeriallyDictatorial F) : IsStrongPareto F := by
  obtain ⟨l, _, hmem, hl⟩ := h
  intro P x y hweak hstrict
  refine ⟨(hl P x y).2 (serialLE_of_forall_le l P.1 fun i _ => hweak i), ?_⟩
  intro hrev
  exact not_serialLE_reverse l P.1 (fun i _ => hweak i)
    (by obtain ⟨i, hi⟩ := hstrict; exact ⟨i, hmem i, hi⟩) ((hl P y x).1 hrev)

/-- Serial dictatorship preserves unanimous indifference. -/
theorem IsSeriallyDictatorial.preservesUnanimousIndifference
    {F : SocialWelfareFunction (Set.univ : Set (Profile N fun _ => X))}
    (h : IsSeriallyDictatorial F) : PreservesUnanimousIndifference F := by
  obtain ⟨l, _, _, hl⟩ := h
  intro P x y hP
  exact ⟨(hl P x y).2 (serialLE_of_forall_le l P.1 fun i _ => (hP i).1),
    (hl P y x).2 (serialLE_of_forall_le l P.1 fun i _ => (hP i).2)⟩

/-- Serial dictatorship is independent of irrelevant alternatives. -/
theorem IsSeriallyDictatorial.isIIA
    {F : SocialWelfareFunction (Set.univ : Set (Profile N fun _ => X))}
    (h : IsSeriallyDictatorial F) : IsIIA F := by
  obtain ⟨l, _, _, hl⟩ := h
  intro P Q x y hPQ
  rw [hl, hl]
  exact serialLE_congr l P.1 Q.1 hPQ

/-- With finitely many voters and three alternatives, strong Pareto, preservation of
unanimous indifference, and IIA hold exactly for serial dictatorships on the full weak domain. -/
theorem isStrongPareto_and_indifference_and_isIIA_iff_isSeriallyDictatorial [Finite N]
    {F : SocialWelfareFunction (Set.univ : Set (Profile N fun _ => X))}
    {a b c : X} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    IsStrongPareto F ∧ PreservesUnanimousIndifference F ∧ IsIIA F ↔
      IsSeriallyDictatorial F :=
  ⟨fun h => isSeriallyDictatorial_of_isStrongPareto_of_indifference_of_isIIA
    hab hac hbc h.1 h.2.1 h.2.2,
    fun h => ⟨h.isStrongPareto, h.preservesUnanimousIndifference, h.isIIA⟩⟩

private theorem serialLEWith_strict (R : CompletePreference X) (l : List N)
    (P : Profile N fun _ => X) {x y : X}
    (h : ∀ i ∈ l, x ≼[P i] y) (hs : ∃ i ∈ l, x ≺[P i] y) :
    serialLEWith R l P x y ∧ ¬ serialLEWith R l P y x := by
  induction l with
  | nil => simp at hs
  | cons i l ih =>
    have hi := h i (by simp)
    by_cases hrev : y ≼[P i] x
    · have htail : ∃ j ∈ l, x ≺[P j] y := by
        obtain ⟨j, hj, hjs⟩ := hs
        rcases List.mem_cons.1 hj with rfl | hj
        · exact (hjs.2 hrev).elim
        · exact ⟨j, hj, hjs⟩
      obtain ⟨hl, hnl⟩ := ih (fun j hj => h j (by simp [hj])) htail
      refine ⟨Or.inr ⟨⟨hi, hrev⟩, hl⟩, ?_⟩
      rintro (hbad | ⟨_, hbad⟩)
      · exact hbad.2 hi
      · exact hnl hbad
    · refine ⟨Or.inl ⟨hi, hrev⟩, ?_⟩
      rintro (hbad | ⟨hbad, _⟩)
      · exact hbad.2 hi
      · exact hrev hbad.1

private theorem serialLEWith_congr (R : CompletePreference X) (l : List N)
    (P Q : Profile N fun _ => X) {x y : X}
    (h : ∀ i, (x ≼[P i] y ↔ x ≼[Q i] y) ∧
      (y ≼[P i] x ↔ y ≼[Q i] x)) :
    serialLEWith R l P x y ↔ serialLEWith R l Q x y := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [serialLEWith, Preference.lt, AntisymmRel, (h i).1, (h i).2, ih]

/-- Any fixed terminal preference is compatible with strong Pareto in a serial rule. -/
theorem IsSeriallyDictatorialWithTieBreak.isStrongPareto
    {F : SocialWelfareFunction (Set.univ : Set (Profile N fun _ => X))}
    (h : IsSeriallyDictatorialWithTieBreak F) : IsStrongPareto F := by
  obtain ⟨R, l, _, hmem, hl⟩ := h
  intro P x y hweak hstrict
  have hs := serialLEWith_strict R l P.1 (fun i _ => hweak i)
    (by obtain ⟨i, hi⟩ := hstrict; exact ⟨i, hmem i, hi⟩)
  exact ⟨(hl P x y).2 hs.1, fun hrev => hs.2 ((hl P y x).1 hrev)⟩

/-- Fixed terminal tie breaking preserves IIA. -/
theorem IsSeriallyDictatorialWithTieBreak.isIIA
    {F : SocialWelfareFunction (Set.univ : Set (Profile N fun _ => X))}
    (h : IsSeriallyDictatorialWithTieBreak F) : IsIIA F := by
  obtain ⟨R, l, _, _, hl⟩ := h
  intro P Q x y hPQ
  rw [hl, hl]
  exact serialLEWith_congr R l P.1 Q.1 hPQ

/-- Strong Pareto and IIA characterize serial dictatorship with a fixed terminal tie break. -/
theorem isStrongPareto_and_isIIA_iff_isSeriallyDictatorialWithTieBreak [Finite N]
    {F : SocialWelfareFunction (Set.univ : Set (Profile N fun _ => X))}
    {a b c : X} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    IsStrongPareto F ∧ IsIIA F ↔ IsSeriallyDictatorialWithTieBreak F :=
  ⟨fun h => isSeriallyDictatorialWithTieBreak_of_isStrongPareto_of_isIIA
    hab hac hbc h.1 h.2, fun h => ⟨h.isStrongPareto, h.isIIA⟩⟩

end MathEconLib.SocialChoice
