/-
Copyright (c) 2026 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

import MathEconLib.Econometrics.Identification

/-! # Public API pins for identification without linear algebra or probability -/

-- This module is made up of signature tests, which are private by construction.
set_option linter.privateModule false

open MathEconLib.Identification

variable {Model Obs Target : Type*} (M : Set Model) (O : Model → Obs)
  (T : Model → Target) (p : Obs)

example : identifiedSet M O T p = T '' (M ∩ O ⁻¹' {p}) := rfl

example : IsPointIdentified M O T p ↔ ∃ t, identifiedSet M O T p = {t} := Iff.rfl

example (t : Target) : t ∈ identifiedSet M O T p ↔ ∃ m ∈ M, O m = p ∧ T m = t :=
  mem_identifiedSet

example : IsPointIdentified M O T p ↔
    ∃ m ∈ M, O m = p ∧ ∀ m' ∈ M, O m' = p → T m' = T m :=
  isPointIdentified_iff

example (m₁ m₂ : Model) (hm₁ : m₁ ∈ M) (hp₁ : O m₁ = p)
    (hm₂ : m₂ ∈ M) (hp₂ : O m₂ = p) (hne : T m₁ ≠ T m₂) :
    ¬ IsPointIdentified M O T p :=
  not_isPointIdentified_of_ne hm₁ hp₁ hm₂ hp₂ hne

example : identifiedSet M O T p = ∅ ↔ ¬ ∃ m ∈ M, O m = p :=
  identifiedSet_eq_empty_iff

example (h : ¬ ∃ m ∈ M, O m = p) : ¬ IsPointIdentified M O T p := by
  intro hi
  obtain ⟨m, hm, hp, _⟩ := isPointIdentified_iff.mp hi
  exact h ⟨m, hm, hp⟩
