/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Tactic.Linarith

/-!
# The value of learning ecosystem recovery before protecting a site

In recovery state w, protection yields net gain g w relative to declining.
A risk-neutral manager either commits before learning the state or buys perfect
information and then chooses. No claim is made about noisy signals or risk aversion.
Both benchmarks are attained. The fee ceiling is the smaller of expected upside and
expected downside, because the best advance decision already captures their difference
when that difference is positive.
-/

public section

namespace MathEconLib.Optimization.RecoveryDecision

open MathEconLib.Probability

variable {Ω : Type*} [Fintype Ω]

/-- The best advance choice compares the expected net gain with zero. -/
theorem fixed_optimum (d : FinDist Ω) (g : Ω → ℝ) :
    IsGreatest (Set.range fun a : Bool ↦ d.expect (fun w ↦ if a then g w else 0))
      (max 0 (d.expect g)) := by
  constructor
  · rcases le_total 0 (d.expect g) with h | h
    · exact ⟨true, (max_eq_right h).symm⟩
    · exact ⟨false, (d.expect_const (0 : ℝ)).trans (max_eq_left h).symm⟩
  · rintro _ ⟨a, rfl⟩
    cases a
    · exact (d.expect_const (0 : ℝ)).le.trans (le_max_left _ _)
    · exact le_max_right _ _

/-- With perfect observation, protect exactly in states with nonnegative gain.
The choice on a zero-gain state is immaterial. -/
theorem informed_optimum (d : FinDist Ω) (g : Ω → ℝ) :
    IsGreatest (Set.range fun a : Ω → Bool ↦ d.expect (fun w ↦ if a w then g w else 0))
      (d.expect (fun w ↦ max 0 (g w))) := by
  classical
  constructor
  · refine ⟨fun w ↦ decide (0 ≤ g w), ?_⟩
    apply congrArg (fun f : Ω → ℝ ↦ d.expect f)
    funext w
    by_cases h : 0 ≤ g w
    · simp [h, max_eq_right h]
    · simp [h, max_eq_left (le_of_not_ge h)]
  · rintro _ ⟨a, rfl⟩
    apply d.expect_mono
    intro w
    split
    · exact le_max_right _ _
    · exact le_max_left _ _

/-- Expected net gain is expected upside less expected downside. -/
theorem net_gain (d : FinDist Ω) (g : Ω → ℝ) :
    d.expect g = d.expect (fun w ↦ max 0 (g w)) - d.expect (fun w ↦ max 0 (-g w)) := by
  rw [← d.expect_sub]
  apply congrArg (fun f : Ω → ℝ ↦ d.expect f)
  funext w
  rw [Pi.sub_apply]
  rcases le_total 0 (g w) with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_left h, max_eq_right (neg_nonneg.mpr h), zero_sub, neg_neg]

/-- The value of perfect recovery information is limited by both kinds of mistake. -/
theorem information_value (d : FinDist Ω) (g : Ω → ℝ) :
    d.expect (fun w ↦ max 0 (g w)) - max 0 (d.expect g) =
      min (d.expect (fun w ↦ max 0 (g w))) (d.expect (fun w ↦ max 0 (-g w))) := by
  rw [net_gain d g]
  rcases le_total (d.expect (fun w ↦ max 0 (g w))) (d.expect (fun w ↦ max 0 (-g w))) with h | h
  · rw [min_eq_left h, max_eq_left (sub_nonpos.mpr h), sub_zero]
  · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h)]
    linarith

/-- Paying a fixed study fee weakly improves expected payoff iff each expected mistake
cost covers the fee. -/
theorem study_iff (d : FinDist Ω) (g : Ω → ℝ) (fee : ℝ) :
    max 0 (d.expect g) ≤ d.expect (fun w ↦ max 0 (g w)) - fee ↔
      fee ≤ d.expect (fun w ↦ max 0 (g w)) ∧ fee ≤ d.expect (fun w ↦ max 0 (-g w)) := by
  rw [le_sub_comm, information_value d g, le_min_iff]

end MathEconLib.Optimization.RecoveryDecision
