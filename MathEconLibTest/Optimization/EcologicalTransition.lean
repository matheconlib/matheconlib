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

/- With a mandatory bill of six, a budget of eight and no remaining target gaps,
the fixed plan attains four and buying the study attains only three and a half. -/
example {M : Set ℝ} (hm : IsLeast M 6) :
    IsGreatest (branch M (Set.range fun a : Bool ↦
      recovery.expect (fun w ↦ if a then gain w else 0))
      (fun _ : Unit ↦ 1) (fun _ ↦ 0) 2 8) 4 ∧
    IsGreatest (branch M (Set.range fun a : Bool → Bool ↦
      recovery.expect (fun w ↦ if a w then gain w else 0))
      (fun _ : Unit ↦ 1) (fun _ ↦ 0) 2 7) (7 / 2) := by
  have h : Clears (fun _ : Unit ↦ 1) (fun _ ↦ 0) 2 (8 - 6) 1 2 := by
    norm_num [Clears, spend, QuadraticKnapsack.clipped]
  have h' : Clears (fun _ : Unit ↦ 1) (fun _ ↦ 0) 2 (7 - 6) 1 1 := by
    norm_num [Clears, spend, QuadraticKnapsack.clipped]
  have hx := branch_greatest hm (RecoveryDecision.fixed_optimum recovery gain)
    (fun _ ↦ by norm_num) (fun _ ↦ le_rfl) (by norm_num) h
  have hy := branch_greatest hm (RecoveryDecision.informed_optimum recovery gain)
    (fun _ ↦ by norm_num) (fun _ ↦ le_rfl) (by norm_num) h'
  constructor
  · have he : (2 : ℝ) * 2 - QuadraticKnapsack.cost (fun _ : Unit ↦ 1)
        (QuadraticKnapsack.clipped (fun _ ↦ 1) (fun _ ↦ 0) 1) +
        max 0 (recovery.expect gain) = 4 := by
      norm_num [QuadraticKnapsack.cost, QuadraticKnapsack.clipped, recovery,
        FinDist.expect_mixture, FinDist.expect_pure, gain, smul_eq_mul]
    rw [he] at hx
    exact hx
  · have he : (2 : ℝ) * 1 - QuadraticKnapsack.cost (fun _ : Unit ↦ 1)
        (QuadraticKnapsack.clipped (fun _ ↦ 1) (fun _ ↦ 0) 1) +
        recovery.expect (fun w ↦ max 0 (gain w)) = 7 / 2 := by
      norm_num [QuadraticKnapsack.cost, QuadraticKnapsack.clipped, recovery,
        FinDist.expect_mixture, FinDist.expect_pure, gain, smul_eq_mul]
    rw [he] at hy
    exact hy

end

end MathEconLibTest.Optimization.EcologicalTransition
