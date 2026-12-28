/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib.Probability.FinDist.ShortfallSlack
import Mathlib.Tactic.NormNum

/-! # Shortfall slack with distinct atom types and equal means -/

open MathEconLib.Probability MathEconLib.Probability.FinDist

variable {α β : Type*} [Fintype α] [Fintype β]
  (d : FinDist α) (x : α → ℝ) (e : FinDist β) (y : β → ℝ)

example (ε : ℝ) : shortfallSlack d x e y ≤ ε ↔
    ∀ i, e.expect (fun b ↦ max (x i - y b) 0) ≤ d.expect (fun a ↦ max (x i - x a) 0) + ε :=
  (shortfallSlack_le_iff d x e y ε).trans (shortfall_le_add_iff d x e y ε)

example (x' : α → ℝ) (y' : β → ℝ) :
    |shortfallSlack d x e y - shortfallSlack d x' e y'| ≤
      d.expect (fun a ↦ |x a - x' a|) + e.expect (fun b ↦ |y b - y' b|) :=
  abs_shortfallSlack_sub_le d x e y x' y'

-- The single knot of the sure payoff witnesses the entire reverse gap.
example : shortfallSlack (FinDist.pure ()) (fun _ ↦ 1)
    (FinDist.uniform : FinDist Bool) (fun b ↦ if b then 2 else 0) = 1 / 2 := by
  obtain ⟨i, hi⟩ := shortfallSlack_attained (FinDist.pure ()) (fun _ ↦ 1)
    (FinDist.uniform : FinDist Bool) (fun b ↦ if b then 2 else 0)
  rw [hi, expect_pure, expect_eq_sum, Fintype.sum_bool]
  norm_num [uniform_pmf, smul_eq_mul]

-- A strict improvement in the sure payoff still gives zero slack.
example : shortfallSlack d (fun _ ↦ 1) e (fun _ ↦ 2) = 0 := by
  rw [shortfallSlack_const]
  norm_num
