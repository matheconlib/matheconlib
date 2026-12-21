/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib

/-! Greedy extrema at the discounted fixed point and a decreasing tied policy. -/

set_option linter.privateModule false

open MathEconLib.Choice MathEconLib.DynamicProgramming NNReal

example {S A : Type*} [Preorder S] [Fintype S] [LinearOrder A]
    (D : FiniteDecisionProblem S A) (β : ℝ≥0) (hβ : β < 1)
    (menus : ∀ ⦃s t⦄, s ≤ t → StrongSetLE (↑(D.feasible s) : Set A) ↑(D.feasible t))
    (inc : ∀ ⦃a b s t⦄, a ≤ b → s ≤ t →
      D.objective β (D.valueFunction β hβ) s b + D.objective β (D.valueFunction β hβ) t a ≤
        D.objective β (D.valueFunction β hβ) t b + D.objective β (D.valueFunction β hβ) s a) :
    ∃ lo hi : S → A, Monotone lo ∧ Monotone hi ∧ ∀ s,
      IsLeast (ChoiceFunction.ofValue (D.objective β (D.valueFunction β hβ) s)
        ↑(D.feasible s)) (lo s) ∧
      IsGreatest (ChoiceFunction.ofValue (D.objective β (D.valueFunction β hβ) s)
        ↑(D.feasible s)) (hi s) :=
  D.exists_monotone_greedy_extrema β _ menus inc

private def ties : FiniteDecisionProblem Bool Bool where
  feasible _ := Finset.univ
  feasible_nonempty _ := Finset.univ_nonempty
  reward _ _ := 0
  transition s _ := s

/-- Both actions attain the update at every state. Selecting true only at
the lower state is therefore greedy but decreasing. -/
example (β : ℝ≥0) (v : Bool → ℝ) :
    (∀ s, (!s) ∈ ChoiceFunction.ofValue (ties.objective β v s) ↑(ties.feasible s)) ∧
      ¬ Monotone (fun s : Bool ↦ !s) := by
  constructor
  · intro s
    exact (ChoiceFunction.mem_ofValue _).mpr ⟨Finset.mem_univ _, fun _ _ ↦ le_rfl⟩
  · intro h
    have := h (show false ≤ true by decide)
    exact (by decide : ¬ true ≤ false) this
