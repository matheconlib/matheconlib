/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLibExamples
import Mathlib.Tactic.NormNum

/-! # Paid leave through the examples umbrella -/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLibExamples.DynamicProgramming.LeaveBank

noncomputable section

private def law : FinDist Bool :=
  ⟨fun _ ↦ 1 / 2, by constructor <;> norm_num [Fintype.sum_bool]⟩

private theorem mass (i : Bool) : law i = 1 / 2 := rfl

private def loss (i : Bool) : ℝ := if i then 200 else 40

example : leaveValue law loss 1 2 1 = 160 ∧ leaveValue law loss 1 2 2 = 240 ∧
    marginal law loss 1 2 1 = 80 ∧ marginal law loss 1 1 0 = 120 := by
  norm_num [marginal, leaveValue, FinDist.expect, FinDist.pmf_eq_coe, mass,
    Fintype.sum_bool, smul_eq_mul, loss, max_def]

example {α : Type*} [Fintype α] (d : FinDist α) (X : α → ℝ) (β : ℝ)
    (hb : 0 ≤ β) (n : ℕ) : Antitone (marginal d X β n) :=
  marginal_antitone d X β hb n

example (x : ℝ) : leaveValue law loss 1 1 1 ≤ x + leaveValue law loss 1 1 0 ↔
    120 ≤ x := by
  have h := use_day_iff law loss 1 1 0 x
  have he : marginal law loss 1 1 0 = 120 := by
    norm_num [marginal, leaveValue, FinDist.expect, FinDist.pmf_eq_coe, mass,
      Fintype.sum_bool, smul_eq_mul, loss, max_def]
  simpa only [he, one_mul] using h
