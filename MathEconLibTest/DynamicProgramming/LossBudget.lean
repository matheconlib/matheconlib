/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib

/-! A one-time charge and a recurring charge with the same one-period maximum. -/

set_option linter.privateModule false

open MathEconLib.DynamicProgramming.StochasticBellman MathEconLib.Probability NNReal

noncomputable section

example {S A : Type*} [Fintype S] (M : Model S A) (β : ℝ≥0) (hβ : β < 1)
    (w : S → ℝ) :
    valueFunction (residualModel M β w) β hβ = valueFunction M β hβ - w :=
  valueFunction_residualModel M β hβ w

example {S A : Type*} [Fintype S] (M : Model S A) (β : ℝ≥0) (hβ : β < 1)
    (c : S → ℝ) :
    IsLeast {b : S → ℝ | ∀ s, ∀ a ∈ M.menu s,
      c s + (β : ℝ) * (M.row s a).expect b ≤ b s}
      (valueFunction (budgetModel M c) β hβ) :=
  isLeast_lossBudget M β hβ c

private def charge (repeatVisit : Bool) : Model Bool Unit where
  menu _ := {()}
  available _ := by simp
  reward s _ := if s then 1 else 0
  row s _ := FinDist.pure (s && repeatVisit)

private theorem cost (r : Bool) :
    valueFunction (charge r) (1/2) (by norm_num) true = if r then 2 else 1 := by
  let v := valueFunction (charge r) (1/2) (by norm_num)
  have h (s : Bool) : bellman (charge r) (1/2) v s = v s :=
    congrFun (fixed _ _ (by norm_num)) s
  have hf := h false
  have ht := h true
  simp [bellman, score, charge, FinDist.expect_pure] at hf ht
  change v true = _
  cases r <;> simp at ht ⊢ <;> linarith

example : valueFunction (charge false) (1/2) (by norm_num) true = 1 := cost false
example : valueFunction (charge true) (1/2) (by norm_num) true = 2 := cost true

end
