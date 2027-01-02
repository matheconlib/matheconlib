/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib

/-! Public signatures and a case where value increases but the optimal action falls. -/

set_option linter.privateModule false

open MathEconLib.Choice MathEconLib.DynamicProgramming MathEconLib.Probability NNReal
open MathEconLib.DynamicProgramming.StochasticBellman

section Pins

variable {S A : Type*} [Fintype S] [Preorder S] (M : Model S A) (β : ℝ≥0)
    (menus : ∀ ⦃s t⦄, s ≤ t → M.menu s ⊆ M.menu t)
    (reward : ∀ ⦃s t⦄, s ≤ t → ∀ a ∈ M.menu s, M.reward s a ≤ M.reward t a)
    (rows : ∀ ⦃s t⦄, s ≤ t → ∀ a ∈ M.menu s, ∀ v : S → ℝ, Monotone v →
      (M.row s a).expect v ≤ (M.row t a).expect v)

include menus reward rows

example {v : S → ℝ} (hv : Monotone v) :
    Monotone (bellman M β v) :=
  monotone_bellman_of_monotone M β menus reward rows hv

example (hβ : β < 1) : Monotone (valueFunction M β hβ) :=
  monotone_valueFunction M β menus reward rows hβ

example [LinearOrder A] (hβ : β < 1)
    (rise : ∀ ⦃s t⦄, s ≤ t → StrongSetLE (↑(M.menu s) : Set A) ↑(M.menu t))
    (rinc : ∀ ⦃s t⦄, s ≤ t → ∀ a ∈ M.menu s, ∀ b ∈ M.menu t, b ≤ a →
      M.reward s a + M.reward t b ≤ M.reward t a + M.reward s b)
    (pinc : ∀ ⦃s t⦄, s ≤ t → ∀ a ∈ M.menu s, ∀ b ∈ M.menu t, b ≤ a →
      ∀ v : S → ℝ, Monotone v →
        (M.row s a).expect v + (M.row t b).expect v ≤
          (M.row t a).expect v + (M.row s b).expect v)
    {s t : S} (hst : s ≤ t) :
    StrongSetLE (ChoiceFunction.ofValue (score M β (valueFunction M β hβ) s) ↑(M.menu s))
      (ChoiceFunction.ofValue (score M β (valueFunction M β hβ) t) ↑(M.menu t)) :=
  strongSetLE_greedy_of_primitives M β menus reward rows hβ rise rinc pinc hst

end Pins

/-- Investing costs a quarter and moves the low state to the high state.
The high state is absorbing, so investing there wastes the cost. -/
private noncomputable def invest : Model Bool Bool where
  menu _ := Finset.univ
  available _ := Finset.univ_nonempty
  reward s a := (if s then 1 else 0) - (if a then 1 / 4 else 0)
  row s a := FinDist.pure (s || a)

private noncomputable def trial (s : Bool) : ℝ := if s then 2 else 3 / 4

private theorem solved : valueFunction invest (1 / 2) (by norm_num) = trial := by
  symm
  apply (contracts invest (1 / 2) (by norm_num)).fixedPoint_unique
  funext s
  obtain ⟨a, _, ha⟩ := attained invest (1 / 2) trial s
  have h := score_le_bellman invest (1 / 2) trial s (a := !s) (Finset.mem_univ _)
  rw [ha] at h ⊢
  cases s <;> cases a <;> norm_num [score, invest, trial, FinDist.expect_pure] at h <;>
    norm_num [score, invest, trial, FinDist.expect_pure]

/-- The transition rows are increasing at each fixed action. -/
example {s t : Bool} (h : s ≤ t) (a : Bool) (v : Bool → ℝ) (hv : Monotone v) :
    (invest.row s a).expect v ≤ (invest.row t a).expect v := by
  simp only [invest, FinDist.expect_pure]
  apply hv
  cases s <;> cases t <;> cases a <;> simp_all

/-- Reward differences do not vary with the state. -/
example (s t a b : Bool) :
    invest.reward s a + invest.reward t b = invest.reward t a + invest.reward s b := by
  simp only [invest]
  ring

/-- The unique preferred action reverses despite increasing values and ordered rows. -/
example :
    let v := valueFunction invest (1 / 2) (by norm_num)
    v false < v true ∧ 0 < gap invest (1 / 2) v false true false ∧
      gap invest (1 / 2) v true true false < 0 := by
  rw [solved]
  norm_num [gap, score, invest, trial, FinDist.expect_pure]

#print axioms monotone_bellman_of_monotone
#print axioms monotone_valueFunction
#print axioms strongSetLE_greedy_of_primitives
