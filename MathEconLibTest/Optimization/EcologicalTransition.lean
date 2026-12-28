/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib

/-!
# EcologicalTransition public API and application
-/

public section

open MathEconLib.Probability MathEconLib.Optimization
open MathEconLib.Optimization.EcologicalTransition MathEconLib.Optimization.TransitionBudget

namespace MathEconLibTest.Optimization.EcologicalTransition

noncomputable section

/-- Two equally likely outcomes with gains of opposite sign. -/
def recovery : FinDist Bool :=
  FinDist.mixture ⟨1 / 2, by constructor <;> norm_num⟩ (FinDist.pure true) (FinDist.pure false)

/-- Protection is profitable only in the good recovery state. -/
def gain (w : Bool) : ℝ := if w then 3 else -3

/-- One residual dollar produces two units of value. -/
theorem residual (B : ℝ) (hB : 0 ≤ B) :
    IsGreatest (values (fun _ : Unit ↦ 1) (fun _ ↦ 0) 2 B) (2 * B) := by
  have h : Clears (fun _ : Unit ↦ 1) (fun _ ↦ 0) 2 B 1 B := by
    norm_num [Clears, spend, QuadraticKnapsack.clipped, hB]
  have hv := greatest (fun _ ↦ by norm_num) (fun _ ↦ le_rfl) (by norm_num) h
  simpa [QuadraticKnapsack.cost, QuadraticKnapsack.clipped] using hv

/-- A fee of one passes the standalone test but displaces two units of welfare
as the residual budget falls from two to one. -/
theorem reject_study :
    (max 0 (recovery.expect gain) ≤ recovery.expect (fun w ↦ max 0 (gain w)) - 1) ∧
    ¬ ((2 * 2 : ℝ) + max 0 (recovery.expect gain) ≤
      2 * 1 + recovery.expect (fun w ↦ max 0 (gain w))) := by
  rw [RecoveryDecision.study_iff, MathEconLib.Optimization.EcologicalTransition.study_iff]
  norm_num [recovery, FinDist.expect_mixture, FinDist.expect_pure, gain, smul_eq_mul]

example : IsGreatest {w : ℝ | ∃ y : ℝ, 0 ≤ y ∧ y ≤ 2 ∧
    2 - y + (1 / 2) * (NaturalCapital.payoff 4 1 1 (1 / 2) 0 (fun _ ↦ 0) 1 (0 + y) -
      NaturalCapital.payoff 4 1 1 (1 / 2) 0 (fun _ ↦ 0) 1 0) = w} 4 := by
  have h := capital_return 4 1 1 (1 / 2) 0 (fun _ ↦ 0) 1 0 (show (0 : ℝ) ≤ 2 by norm_num)
  rw [show max 1 ((1 / 2) * NaturalCapital.price 4 1 (1 / 2) 0 1) * 2 = 4 by
    norm_num [NaturalCapital.price]] at h
  exact h

end

end MathEconLibTest.Optimization.EcologicalTransition
