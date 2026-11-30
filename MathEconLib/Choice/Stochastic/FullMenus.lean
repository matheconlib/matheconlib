/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Choice.Stochastic.Menus

/-!
# Coordinates of a normalized full-menu stochastic choice rule

A probability attached to an alternative outside the menu is extended by zero.
The empty menu therefore contributes no extra observation.

## References and provenance

Menu-indexed adapter developed by Victor H. Aguiar for MathEconLib.
-/

@[expose] public section

set_option autoImplicit false

namespace MathEconLib.Choice.Stochastic.FullMenus

open Menus
open MathEconLib.Probability

variable {X : Type*} [DecidableEq X]

abbrev FullRule (X : Type*) := Rule (Set.univ : Set (Menu X))

/-- The ordinary real-valued coordinates used by the Block–Marschak transform. -/
def raw (p : FullRule X) (A : Finset X) (x : X) : ℝ :=
  if hx : x ∈ A then (p ⟨⟨A, ⟨x, hx⟩⟩, Set.mem_univ _⟩).pmf ⟨x, hx⟩ else 0

@[simp] theorem raw_of_mem (p : FullRule X) {A : Finset X} {x : X} (hx : x ∈ A) :
    raw p A x = (p ⟨⟨A, ⟨x, hx⟩⟩, Set.mem_univ _⟩).pmf ⟨x, hx⟩ := by simp [raw, hx]

@[simp] theorem raw_of_not_mem (p : FullRule X) {A : Finset X} {x : X} (hx : x ∉ A) :
    raw p A x = 0 := by simp [raw, hx]

theorem raw_nonneg (p : FullRule X) (A : Finset X) (x : X) : 0 ≤ raw p A x := by
  by_cases hx : x ∈ A
  · rw [raw_of_mem p hx]
    exact FinDist.nonneg _ _
  · rw [raw_of_not_mem p hx]

theorem raw_sum (p : FullRule X) (A : Finset X) (hA : A.Nonempty) :
    ∑ x ∈ A, raw p A x = 1 := by
  rw [← Finset.sum_attach A, Finset.attach_eq_univ]
  simpa only [raw_of_mem p (Subtype.property _)] using
    (p ⟨⟨A, hA⟩, Set.mem_univ _⟩).sum_one

end MathEconLib.Choice.Stochastic.FullMenus
