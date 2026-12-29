/-
Copyright (c) 2026 Jingyuan Li and Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingyuan Li, Sven Hardy Benson
-/
module

import MathEconLib

/-! # Shortfall slack with distinct atom types and equal means -/

open MathEconLib.Probability MathEconLib.Probability.FinDist

variable {α β : Type*} [Fintype α] [Fintype β]
  (d : FinDist α) (x : α → ℝ) (e : FinDist β) (y : β → ℝ)

example : IncreasingConcaveLE d x e y ↔
    ∀ i, e.expect (fun b ↦ max (x i - y b) 0) ≤ d.expect (fun a ↦ max (x i - x a) 0) :=
  increasingConcaveLE_iff_knots d x e y

example : 0 ≤ shortfallSlack d x e y :=
  shortfallSlack_nonneg d x e y

example : shortfallSlack d x e y = 0 ↔ IncreasingConcaveLE d x e y :=
  shortfallSlack_eq_zero_iff d x e y

example {γ δ : Type*} [Fintype γ] [Fintype δ] [DecidableEq γ] [DecidableEq δ]
    (f : α → γ) (g : β → δ) (u : γ → ℝ) (v : δ → ℝ) :
    shortfallSlack (d.map f) u (e.map g) v = shortfallSlack d (u ∘ f) e (v ∘ g) :=
  shortfallSlack_map d e f g u v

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

-- Jingyuan Li's two client examples from the review of PR #1704.

-- The finite test proves dominance, so the least slack is zero.
example : shortfallSlack (FinDist.uniform : FinDist Bool) (fun b ↦ if b then 2 else 0)
    (FinDist.pure ()) (fun _ ↦ 1) = 0 := by
  rw [shortfallSlack_eq_zero_iff, increasingConcaveLE_iff_knots]
  intro i
  cases i <;>
    norm_num [expect_pure, expect_eq_sum, Fintype.sum_bool, uniform_pmf, smul_eq_mul]

-- Knots and atoms may both move: compare the marginals of any two couplings.
example {α α' β β' : Type*} [Fintype α] [Fintype α'] [Fintype β] [Fintype β']
    [DecidableEq α] [DecidableEq α'] [DecidableEq β] [DecidableEq β']
    (π : FinDist (α × α')) (ρ : FinDist (β × β'))
    (x : α → ℝ) (x' : α' → ℝ) (y : β → ℝ) (y' : β' → ℝ) :
    |shortfallSlack (π.map Prod.fst) x (ρ.map Prod.fst) y -
        shortfallSlack (π.map Prod.snd) x' (ρ.map Prod.snd) y'| ≤
      π.expect (fun p ↦ |x p.1 - x' p.2|) + ρ.expect (fun q ↦ |y q.1 - y' q.2|) := by
  rw [shortfallSlack_map, shortfallSlack_map]
  exact abs_shortfallSlack_sub_le π (x ∘ Prod.fst) ρ (y ∘ Prod.fst) (x' ∘ Prod.snd)
    (y' ∘ Prod.snd)
