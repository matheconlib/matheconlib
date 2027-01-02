/-
Copyright (c) 2026 Bo Cowgill, Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill, Yuanhongde Wang
-/
module

import MathEconLib.Welfare

/-! # Public contracts for ordinal Pareto efficiency -/

-- This module contains only anonymous checks.
set_option linter.privateModule false

namespace MathEconLib.Welfare.Tests

open Preferences

variable {I J X Y : Type*} (R : I → Preference X) (F : Set X) (x y : X)

example : (unanimousPreference R).le x y ↔ ∀ i, (R i).le x y :=
  unanimousPreference_le_iff R x y

example : ParetoImprovement R x y ↔ (∀ i, (R i).le x y) ∧ ∃ i, (R i).lt x y :=
  Iff.rfl

example : (unanimousPreference R).lt x y ↔ ParetoImprovement R x y :=
  unanimousPreference_lt_iff R x y

example : IsParetoEfficient R F x ↔
    (letI := (unanimousPreference R).toPreorder; Maximal (· ∈ F) x) :=
  isParetoEfficient_iff_maximal R F x

example : IsWeaklyParetoEfficient R F x ↔ x ∈ F ∧ ∀ y ∈ F, ¬ ∀ i, (R i).lt x y :=
  isWeaklyParetoEfficient_iff R F x

example [Nonempty I] (hx : x ∈ Choice.maximizers (unanimousPreference R) F) :
    IsWeaklyParetoEfficient R F x :=
  (isParetoEfficient_of_mem_maximizers hx).isWeaklyParetoEfficient

example [Nonempty I] (hx : IsParetoEfficient R F x) : IsWeaklyParetoEfficient R F x :=
  hx.isWeaklyParetoEfficient

example [IsEmpty I] :
    (IsParetoEfficient R F x ↔ x ∈ F) ∧ ¬ IsWeaklyParetoEfficient R F x :=
  ⟨isParetoEfficient_iff_mem_of_isEmpty R F x, not_isWeaklyParetoEfficient_of_isEmpty R F x⟩

example (hx : x ∉ F) : ¬ IsParetoEfficient R F x ∧ ¬ IsWeaklyParetoEfficient R F x :=
  ⟨fun h ↦ hx h.1, fun h ↦ hx h.1⟩

example : ¬ IsParetoEfficient R ∅ x ∧ ¬ IsWeaklyParetoEfficient R ∅ x :=
  ⟨fun h ↦ h.1, fun h ↦ h.1⟩

section AgentRestriction

variable (A B : Set I)

example : (unanimousPreference (A.domRestrict R)).le x y ↔ ∀ i ∈ A, (R i).le x y :=
  unanimousPreference_domRestrict_le_iff R A x y

example : ParetoImprovement (A.domRestrict R) x y ↔
    (∀ i ∈ A, (R i).le x y) ∧ ∃ i ∈ A, (R i).lt x y :=
  paretoImprovement_domRestrict_iff R A x y

example : UnanimousStrictImprovement (A.domRestrict R) x y ↔ ∀ i ∈ A, (R i).lt x y :=
  unanimousStrictImprovement_domRestrict_iff R A x y

example (hAB : A ⊆ B) (hx : IsWeaklyParetoEfficient (A.domRestrict R) F x) :
    IsWeaklyParetoEfficient (B.domRestrict R) F x :=
  hx.domRestrict_mono hAB

example : IsParetoEfficient ((Set.univ : Set I).domRestrict R) F x ↔ IsParetoEfficient R F x :=
  isParetoEfficient_domRestrict_univ_iff R

example : IsWeaklyParetoEfficient ((Set.univ : Set I).domRestrict R) F x ↔
    IsWeaklyParetoEfficient R F x :=
  isWeaklyParetoEfficient_domRestrict_univ_iff R

-- For the empty subset, no one can witness a strict gain, and everyone vacuously gains strictly.
example : (IsParetoEfficient ((∅ : Set I).domRestrict R) F x ↔ x ∈ F) ∧
    ¬ IsWeaklyParetoEfficient ((∅ : Set I).domRestrict R) F x := by simp

-- Adoption benefits only household true. Counting just household false removes the strict gain.
example :
    let u := fun i a : Bool ↦ if i && a then (1 : ℕ) else 0
    let P := fun i ↦ Preference.ofUtility (u i)
    IsParetoEfficient (({false} : Set Bool).domRestrict P) Set.univ false ∧
      ¬ IsParetoEfficient P Set.univ false := by
  intro u P
  have hrep (i : Bool) : (P i).IsRepresentedBy (u i) := Preference.isRepresentedBy_ofUtility _
  constructor
  · refine (isParetoEfficient_iff _ _ _).2 ⟨Set.mem_univ _, fun z _ hz ↦ ?_⟩
    obtain ⟨i, hi, hlt⟩ := ((paretoImprovement_domRestrict_iff P {false} false z).1 hz).2
    rw [Set.mem_singleton_iff] at hi
    subst i
    exact (lt_irrefl (0 : ℕ)) ((hrep false).lt_iff_lt.1 hlt)
  · intro hx
    apply ((isParetoEfficient_iff _ _ _).1 hx).2 true (Set.mem_univ _)
    refine ⟨(unanimousPreference_le_iff P false true).2 ?_, true,
      (hrep true).lt_iff_lt.2 Nat.zero_lt_one⟩
    intro i
    exact (hrep i false true).2 (by cases i <;> decide)

end AgentRestriction

section Representation

variable {V : I → Type*} [∀ i, Preorder (V i)] (u : (i : I) → X → V i)
    (hu : ∀ i, (R i).IsRepresentedBy (u i))

example : (unanimousPreference R).IsRepresentedBy (fun z i ↦ u i z) :=
  isRepresentedBy_unanimousPreference hu

example : ParetoImprovement R x y ↔ (fun i ↦ u i x) < (fun i ↦ u i y) :=
  paretoImprovement_iff_lt hu

example : UnanimousStrictImprovement R x y ↔ ∀ i, u i x < u i y :=
  unanimousStrictImprovement_iff_strongLT hu

example : IsParetoEfficient R F x ↔ MaximalFor (· ∈ F) (fun z i ↦ u i z) x :=
  isParetoEfficient_iff_maximalFor hu

end Representation

-- Each agent may change to a different utility scale. Equality transports both efficiency tests.
example {U V : I → Type*} [∀ i, LinearOrder (U i)] [∀ i, Preorder (V i)]
    (u : (i : I) → X → U i) (g : (i : I) → U i → V i) (hg : ∀ i, StrictMono (g i)) :
    (fun i ↦ Preference.ofUtility (u i)) = fun i ↦ Preference.ofUtility (g i ∘ u i) :=
  funext fun i ↦ (Preference.isRepresentedBy_iff_eq_ofUtility _ _).1
    ((Preference.isRepresentedBy_ofUtility (u i)).comp_strictMono (hg i))

-- Relabel both the agents and the outcomes, keeping every feasible alternative available.
example (a : J ≃ I) (e : Y ≃ X) (z : Y) :
    IsParetoEfficient (fun j ↦ (R (a j)).comap e) (e ⁻¹' F) z ↔ IsParetoEfficient R F (e z) :=
  (isParetoEfficient_reindex_iff (fun i ↦ (R i).comap e) a.surjective).trans
    (isParetoEfficient_comap_iff R e (fun w _ ↦ e.surjective w))

example (a : J ≃ I) (e : Y ≃ X) (z : Y) :
    IsWeaklyParetoEfficient (fun j ↦ (R (a j)).comap e) (e ⁻¹' F) z ↔
      IsWeaklyParetoEfficient R F (e z) :=
  (isWeaklyParetoEfficient_reindex_iff (fun i ↦ (R i).comap e) a.surjective).trans
    (isWeaklyParetoEfficient_comap_iff R e (fun w _ ↦ e.surjective w))

example (z : F) :
    IsParetoEfficient (fun i ↦ (R i).comap Subtype.val) Set.univ z ↔ IsParetoEfficient R F ↑z :=
  isParetoEfficient_subtype_iff R F z

example (z : F) :
    IsWeaklyParetoEfficient (fun i ↦ (R i).comap Subtype.val) Set.univ z ↔
      IsWeaklyParetoEfficient R F ↑z :=
  isWeaklyParetoEfficient_subtype_iff R F z

-- The source menu may distinguish actions that have the same outcome.
example (f : Y → X) (C : Set Y) (a : Y) :
    IsParetoEfficient (fun i ↦ (R i).comap f) C a ↔ a ∈ C ∧ IsParetoEfficient R (f '' C) (f a) :=
  isParetoEfficient_comap_image_iff R f C a

example (f : Y → X) (C : Set Y) (a : Y) :
    IsWeaklyParetoEfficient (fun i ↦ (R i).comap f) C a ↔
      a ∈ C ∧ IsWeaklyParetoEfficient R (f '' C) (f a) :=
  isWeaklyParetoEfficient_comap_image_iff R f C a

-- Only action false is admissible. Both actions produce x, which is efficient on the image.
example :
    IsParetoEfficient R ((fun _ : Bool ↦ x) '' {false}) x ∧
      ¬ IsParetoEfficient (fun i ↦ (R i).comap (fun _ : Bool ↦ x)) {false} true := by
  constructor
  · have himage : (fun _ : Bool ↦ x) '' {false} = {x} := Set.image_singleton
    rw [himage, isParetoEfficient_iff_maximal]
    simp only [Set.mem_singleton_iff, maximal_eq_iff]
  · exact fun h ↦ Bool.noConfusion (Set.mem_singleton_iff.mp h.1)

example {C : Set X} (hx : IsParetoEfficient R F x) (hCF : C ⊆ F) (hcx : x ∈ C) :
    IsParetoEfficient R C x :=
  hx.mono hCF hcx

example {C : Set X} (hx : IsWeaklyParetoEfficient R F x) (hCF : C ⊆ F) (hcx : x ∈ C) :
    IsWeaklyParetoEfficient R C x :=
  hx.mono hCF hcx

-- Two agents split a budget. Actions spend it all and always report the label false.
-- With free disposal and either label feasible, recover the entire efficient frontier.
example (B p q : ℕ) (label : Bool) :
    let R := fun i : Bool ↦ Preference.ofUtility
      (fun z : ℕ × ℕ × Bool ↦ if i then z.1 else z.2.1)
    let S := {z : ℕ × ℕ × Bool | z.1 + z.2.1 ≤ B}
    IsParetoEfficient R S (p, q, label) ↔ p + q = B := by
  intro R S
  let f := fun k : ℕ ↦ (k, B - k, false)
  let C := {k : ℕ | k ≤ B}
  have hf : Set.MapsTo f C S := fun _ hk ↦ (Nat.add_sub_of_le hk).le
  have hcof (z) (hz : z ∈ S) : ∃ k ∈ C, (unanimousPreference R).le z (f k) := by
    change z.1 + z.2.1 ≤ B at hz
    refine ⟨z.1, (Nat.le_add_right _ _).trans hz, ?_⟩
    intro i
    cases i
    · exact Nat.le_sub_of_add_le' hz
    · exact Nat.le_refl _
  rw [isParetoEfficient_iff_exists_comap_of_cofinal R f hf (fun z hz _ ↦ hcof z hz)]
  constructor
  · rintro ⟨_, k, hk, h₁, h₂⟩
    have hkB : k ≤ B := hk.1
    have hp : p = k := Nat.le_antisymm (h₁ true) (h₂ true)
    have hq : q = B - k := Nat.le_antisymm (h₁ false) (h₂ false)
    rw [hp, hq, Nat.add_sub_of_le hkB]
  · intro h
    have hp : p ≤ B := (Nat.le_add_right p q).trans h.le
    rw [Nat.eq_sub_of_add_eq' h]
    refine ⟨show p + (B - p) ≤ B from (Nat.add_sub_of_le hp).le, p, ⟨hp, ?_⟩,
      fun _ ↦ Nat.le_refl _, fun _ ↦ Nat.le_refl _⟩
    intro k hk hpk
    have hkp : k = p :=
      Nat.le_antisymm (Nat.le_of_sub_le_sub_left hk (hpk false)) (hpk true)
    subst k
    exact (unanimousPreference R).le_rfl

-- Each agent separately can get a unit, but they cannot both do so with the same action.
-- Giving the unit to just one agent is efficient on actions, not on the larger menu.
example :
    let R := fun i : Bool ↦ Preference.ofUtility (fun z : Bool → ℕ ↦ z i)
    let f := fun a i : Bool ↦ if i = a then (1 : ℕ) else 0
    let S := {z : Bool → ℕ | ∀ i, z i ≤ 1}
    Set.MapsTo f Set.univ S ∧ (∀ z ∈ S, ∀ i, ∃ a, (R i).le z (f a)) ∧
      IsParetoEfficient (fun i ↦ (R i).comap f) Set.univ false ∧
      ¬ IsParetoEfficient R S (f false) := by
  intro R f S
  have hf : Set.MapsTo f Set.univ S := by
    intro a _ i
    cases a <;> cases i <;> decide
  refine ⟨hf, fun z hz i ↦ ⟨i, ?_⟩, ⟨Set.mem_univ _, ?_⟩, ?_⟩
  · change z i ≤ f i i
    simpa [f] using hz i
  · intro b _ hb
    cases b
    · exact (unanimousPreference R).le_rfl
    · exact absurd (show 1 ≤ 0 from hb false) (by decide)
  · intro hx
    have h : (unanimousPreference R).le (f false) (fun _ ↦ 1) :=
      hf (Set.mem_univ false)
    have hone : (fun _ ↦ 1) ∈ S := fun _ ↦ Nat.le_refl _
    exact absurd (show 1 ≤ 0 from hx.2 hone h true) (by decide)

end MathEconLib.Welfare.Tests
