/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib.DynamicProgramming.AdaptiveObservation
import Mathlib.Tactic.NormNum

/-! # A survey that only pays through a contingent audit -/

-- All declarations in this regression test are local to the example.
set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.DynamicProgramming.AdaptiveObservation

namespace SurveyExample

private noncomputable def act (s : ℕ) : ℝ := if s = 2 then 8 else 0

private def tests (s : ℕ) : Finset Unit := if s < 2 then {()} else ∅

private noncomputable def price (_ : ℕ) (_ : Unit) : ℝ := 1

private noncomputable def response (_ : ℕ) (_ : Unit) : FinDist Bool := FinDist.uniform

private def update (s : ℕ) (_ : Unit) (r : Bool) : ℕ :=
  if s = 0 then (if r then 1 else 3) else 2

private noncomputable def one (s : ℕ) : ℝ := if s = 1 then 7 else act s

private theorem after_one (s : ℕ) :
    IsGreatest (payoffs act tests price response update 1 s) (one s) := by
  have h : ∀ t, IsGreatest (payoffs act tests price response update 0 t) (act t) := by
    intro t
    simp [payoffs, IsGreatest, upperBounds]
  rw [step act tests price response update h]
  by_cases hs : s < 2
  · have he : s = 0 ∨ s = 1 := by omega
    rcases he with rfl | rfl <;>
      norm_num [IsGreatest, upperBounds, one, act, tests, response, update, price,
        FinDist.expect_eq_sum, FinDist.uniform_pmf, Fintype.sum_bool]
  · have hn : s ≠ 1 := by omega
    simp [tests, hs, one, hn, IsGreatest, upperBounds]

-- With one opportunity the survey is rejected. With two it is worth 7/2 minus its fee.
example : IsGreatest (payoffs act tests price response update 1 0) 0 :=
  after_one 0

example : IsGreatest (payoffs act tests price response update 2 0) (5 / 2) := by
  rw [step act tests price response update after_one]
  norm_num [IsGreatest, upperBounds, one, act, tests, response, update, price,
    FinDist.expect_eq_sum, FinDist.uniform_pmf, Fintype.sum_bool]

end SurveyExample
