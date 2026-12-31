/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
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

-- The three-point L is not a rectangle. The test works at its elbow for all
-- populations. At either tip it works exactly when the obstructed group is empty.
example (a b : Bool) (hab : a = false ∨ b = false) :
    let C : Set (Bool × Bool) := {p | p.1 = false ∨ p.2 = false}
    (∀ (P : I → Preference Bool) (Q : J → Preference Bool),
      IsParetoEfficient
          (Sum.elim (fun i ↦ (P i).comap Prod.fst) (fun j ↦ (Q j).comap Prod.snd)) C (a, b) ↔
        IsParetoEfficient P {u | (u, b) ∈ C} a ∧ IsParetoEfficient Q {v | (a, v) ∈ C} b) ↔
      (Nonempty I → b = false) ∧ (Nonempty J → a = false) := by
  intro C
  rw [forall_isParetoEfficient_at_iff_fibers_eq_projections I J (show (a, b) ∈ C from hab)]
  have h₁ : {u | (u, b) ∈ C} = Prod.fst '' C ↔ b = false := by
    constructor
    · intro h
      have ht : true ∈ {u | (u, b) ∈ C} := by
        rw [h]
        exact ⟨(true, false), Or.inr rfl, rfl⟩
      exact Or.resolve_left ht (by decide : true ≠ false)
    · intro h
      exact Set.Subset.antisymm (fun u hu ↦ ⟨(u, b), hu, rfl⟩) (fun _ _ ↦ Or.inr h)
  have h₂ : {v | (a, v) ∈ C} = Prod.snd '' C ↔ a = false := by
    constructor
    · intro h
      have ht : true ∈ {v | (a, v) ∈ C} := by
        rw [h]
        exact ⟨(false, true), Or.inl rfl, rfl⟩
      exact Or.resolve_right ht (by decide : true ≠ false)
    · intro h
      exact Set.Subset.antisymm (fun v hv ↦ ⟨(a, v), hv, rfl⟩) (fun _ _ ↦ Or.inl h)
  simp only [h₁, h₂]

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

end MathEconLib.Welfare.Tests
