/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.AssetPricing.CallMomentBound
import Mathlib.Tactic.NormNum

/-! # Numerical controls for the sharp moment bounds -/

@[expose] public section

noncomputable section

open MathEconLib.Probability MathEconLibExamples.CallMomentBound

namespace MathEconLibTest.CallMomentBound

/-- The first two moments do not determine a call payoff. -/
theorem same_moments_distinct_calls :
    let μ := twoAtom ⟨1/2, by norm_num, by norm_num⟩
    let ν := twoAtom ⟨4/5, by norm_num, by norm_num⟩
    let X : Bool → ℝ := fun ω ↦ if ω then 3 else 1
    let Y : Bool → ℝ := fun ω ↦ if ω then 5/2 else 0
    μ.expect X = 2 ∧ ν.expect Y = 2 ∧
      μ.expect (fun ω ↦ X ω ^ 2) = 5 ∧ ν.expect (fun ω ↦ Y ω ^ 2) = 5 ∧
      μ.expect (fun ω ↦ payoff 2 (X ω)) = 1/2 ∧
      ν.expect (fun ω ↦ payoff 2 (Y ω)) = 2/5 := by
  norm_num [expect_twoAtom, payoff, max_def]

/-- Nonnegative support prevents using the symmetric sharp law when r exceeds K. -/
theorem support_is_load_bearing :
    let μ := twoAtom ⟨(1 : ℝ)/2, by norm_num, by norm_num⟩
    let X : Bool → ℝ := fun ω ↦ if ω then 4 else -2
    μ.expect X = 1 ∧ μ.expect (fun ω ↦ X ω ^ 2) = 10 ∧
      μ.expect (fun ω ↦ payoff 1 (X ω)) = 3/2 ∧ (1 : ℝ) - 1/10 < 3/2 := by
  norm_num [expect_twoAtom, payoff, max_def]

/-- The nonnegative two-atom support attains the second branch. -/
theorem support_branch_witness :
    let μ := twoAtom ⟨(1 : ℝ)/10, by norm_num, by norm_num⟩
    let X : Bool → ℝ := fun ω ↦ if ω then 10 else 0
    μ.expect X = 1 ∧ μ.expect (fun ω ↦ X ω ^ 2) = 10 ∧
      μ.expect (fun ω ↦ payoff 1 (X ω)) = 9/10 := by
  norm_num [expect_twoAtom, payoff, max_def]

/-- Deterministic and zero-strike cases are included, not limiting conventions. -/
theorem degenerate_control :
    (FinDist.pure true).expect (fun _ ↦ payoff 2 2) = 0 ∧
      (FinDist.pure true).expect (fun _ ↦ payoff 0 2) = 2 := by
  norm_num [FinDist.expect_pure, payoff, max_def]

/-- Both formulas agree at q=2Km. -/
theorem boundary_control : ((2 : ℝ)-3+3)/2 = 2-3*2^2/12 := by norm_num

end MathEconLibTest.CallMomentBound
