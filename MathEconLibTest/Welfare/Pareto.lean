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

-- One score recovers the entire efficient frontier, even without a unanimous greatest
-- outcome. Feasibility must still be checked separately from IsMaxOn.
example (hF : F.Finite) :
    ∃ s : X → ℕ, (∀ a, ∀ b ∈ F, ParetoImprovement R a b → s a < s b) ∧
      ∀ a, IsParetoEfficient R F a ↔ a ∈ F ∧ IsMaxOn s F a := by
  let P := unanimousPreference R
  let := P.toPreorder
  obtain ⟨s, _, hstrict, heq⟩ :=
    (exists_pareto_score_maximizers_iff R hF {a | IsParetoEfficient R F a}).mpr (by
      refine ⟨fun hne ↦ hF.exists_maximal hne, ?_⟩
      intro a ha
      refine ⟨ha, fun b hb hab ↦ ⟨hb, ?_⟩⟩
      intro c hc hbc
      exact P.le_trans (ha.2 hc (P.le_trans hab hbc)) hab)
  refine ⟨s, hstrict, fun a ↦ ?_⟩
  rw [← Choice.mem_maximizers_ofUtility, heq]
  rfl

-- A consumer values both upgrades equally above the status quo. Efficiency alone
-- cannot justify retaining upgrade 1 but dropping upgrade 2.
example :
    let P := fun _ : Unit ↦ Preference.ofUtility (fun a : Fin 3 ↦ min a.val 1)
    IsParetoEfficient P Set.univ 1 ∧
      ¬ ∃ s : Fin 3 → ℕ, (∀ a b, (unanimousPreference P).le a b → s a ≤ s b) ∧
        (∀ a, ∀ b ∈ Set.univ, ParetoImprovement P a b → s a < s b) ∧
        Choice.maximizers (Preference.ofUtility s) Set.univ = {1} := by
  intro P
  constructor
  · exact ⟨Set.mem_univ _, fun b _ _ _ ↦ min_le_right b.val 1⟩
  · intro hs
    have h := (exists_pareto_score_maximizers_iff P Set.finite_univ {1}).mp hs
    have htwo := (h.2 1 rfl).2 2 (Set.mem_univ _) (fun _ ↦ le_refl (1 : ℕ))
    exact (by decide : (2 : Fin 3) ≠ 1) (Set.mem_singleton_iff.mp htwo)

-- Selecting every outcome requires no positive score: there are no outside vertices.
example [Nonempty X] (heff : ∀ a, IsParetoEfficient R Set.univ a) :
    ∃ s : X → ℕ, (∀ a, s a ≤ 0) ∧
      (∀ a b, (unanimousPreference R).le a b → s a ≤ s b) ∧
      (∀ a b, ParetoImprovement R a b → s a < s b) ∧
      Choice.maximizers (Preference.ofUtility s) Set.univ = Set.univ := by
  apply (exists_bounded_pareto_score_maximizers_iff R Set.univ_nonempty
    (fun a _ ↦ ⟨heff a, fun b _ ↦ Set.mem_univ b⟩) 0).mpr
  intro C hout _
  have hempty := Finset.eq_empty_of_forall_notMem fun a ha ↦ hout a ha (Set.mem_univ a)
  simp [hempty]

-- Two comparable rejected outcomes already rule out binary scores.
example {T : Set X} (hne : T.Nonempty)
    (hT : ∀ a ∈ T, IsParetoEfficient R Set.univ a ∧
      ∀ b, (unanimousPreference R).le a b → b ∈ T)
    (hx : x ∉ T) (hy : y ∉ T) (hxy : ParetoImprovement R x y) :
    ¬ ∃ s : X → ℕ, (∀ a, s a ≤ 1) ∧
      (∀ a b, (unanimousPreference R).le a b → s a ≤ s b) ∧
      (∀ a b, ParetoImprovement R a b → s a < s b) ∧
      Choice.maximizers (Preference.ofUtility s) Set.univ = T := by
  classical
  intro hs
  have hne' : x ≠ y := by
    rintro rfl
    exact (unanimousPreference R).lt_irrefl x ((unanimousPreference_lt_iff R x x).mpr hxy)
  have h := (exists_bounded_pareto_score_maximizers_iff R hne hT 1).mp hs {x, y}
    (by simp [hx, hy]) (by simpa using IsChain.pair hxy)
  simp [hne'] at h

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

end MathEconLib.Welfare.Tests
