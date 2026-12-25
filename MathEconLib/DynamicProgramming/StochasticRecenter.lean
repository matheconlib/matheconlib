/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.StochasticBellman
import Mathlib.Tactic.Ring

/-!
# Reward recentering for stochastic Bellman models

Subtract a trial continuation from the one-step score. This shifts the
discounted fixed point by precisely that continuation while preserving
action gaps, feasible menus and transition rows. The result uses the
existing stochastic Bellman model, without introducing a second
decision-problem carrier.

This is the stochastic Bellman form of potential-based reward shaping
(Ng, Harada and Russell, 1999). It also makes value-error coordinates
explicit for residual certificates.

## Tags

Bellman equation, reward shaping, residual certificates, action gaps
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability NNReal

namespace MathEconLib.DynamicProgramming.StochasticBellman

variable {S A : Type*} [Fintype S] (M : Model S A)

/-- Retain legal actions and transition laws, and replace reward by the
one-step score minus the trial continuation. -/
def Model.recenter (β : ℝ≥0) (v : S → ℝ) : Model S A where
  menu := M.menu
  available := M.available
  row := M.row
  reward := fun s a ↦ score M β v s a - v s

/-- Translate the one-step score before maximizing. -/
theorem score_recenter (β : ℝ≥0) (v w : S → ℝ) (s : S) (a : A) :
    score (M.recenter β v) β w s a = score M β (fun t ↦ v t + w t) s a - v s := by
  change score M β v s a - v s + (β : ℝ) * (M.row s a).expect w = _
  unfold score
  have hadd : (M.row s a).expect (fun t ↦ v t + w t) =
      (M.row s a).expect v + (M.row s a).expect w := (M.row s a).expect_add v w
  rw [hadd]
  ring

/-- Exact conjugacy of stochastic Bellman operators, with all ties retained. -/
theorem bellman_recenter (β : ℝ≥0) (v w : S → ℝ) (s : S) :
    bellman (M.recenter β v) β w s = bellman M β (fun t ↦ v t + w t) s - v s := by
  obtain ⟨a,ha,he⟩ := attained M β (fun t ↦ v t + w t) s
  obtain ⟨b,hb,hf⟩ := attained (M.recenter β v) β w s
  apply le_antisymm
  · rw [hf,score_recenter]
    exact sub_le_sub_right (score_le_bellman M β _ s hb) _
  · rw [he,←score_recenter]
    exact score_le_bellman (M.recenter β v) β w s ha

/-- Action rankings and ties are preserved even away from the fixed point. -/
theorem gap_recenter (β : ℝ≥0) (v w : S → ℝ) (s : S) (a b : A) :
    gap (M.recenter β v) β w s a b = gap M β (fun t ↦ v t + w t) s a b := by
  unfold gap
  rw [score_recenter,score_recenter]
  ring

/-- The optimal error is itself the discounted value of the recentered model. -/
theorem valueFunction_recenter (β : ℝ≥0) (hβ : β < 1) (v : S → ℝ) :
    valueFunction (M.recenter β v) β hβ = fun s ↦ valueFunction M β hβ s - v s := by
  symm
  apply (contracts (M.recenter β v) β hβ).fixedPoint_unique
  funext s
  rw [bellman_recenter]
  have he : (fun t ↦ v t + (valueFunction M β hβ t - v t)) = valueFunction M β hβ := by
    funext t
    ring
  rw [he,fixed]

/-- At the original optimum, zero recentered rewards identify maximizing
actions and all feasible rewards are nonpositive. -/
theorem recenter_optimum_reward_nonpos (β : ℝ≥0) (hβ : β < 1) (s : S)
    {a : A} (ha : a ∈ M.menu s) :
    (M.recenter β (valueFunction M β hβ)).reward s a ≤ 0 := by
  change score M β (valueFunction M β hβ) s a - valueFunction M β hβ s ≤ 0
  apply sub_nonpos.mpr
  exact (score_le_bellman M β _ s ha).trans_eq (congrFun (fixed M β hβ) s)

theorem recenter_optimum_reward_zero_iff (β : ℝ≥0) (hβ : β < 1) (s : S) (a : A) :
    (M.recenter β (valueFunction M β hβ)).reward s a = 0 ↔
      score M β (valueFunction M β hβ) s a = valueFunction M β hβ s :=
  sub_eq_zero

end MathEconLib.DynamicProgramming.StochasticBellman
