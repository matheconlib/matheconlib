/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Probability.FinDist.ObservableMixture
import Mathlib.Tactic.NormNum

/-!
# Two complementary signals under a common lottery

One of two indicators is active in each state. Either indicator can individually have mean one,
but their joint mean cannot be the all-ones vector. The unit-weight portfolio has payoff one in
each state and payoff two at the proposed means.
-/

@[expose] public section

namespace MathEconLib.Examples.Probability.ComplementarySignals

open MathEconLib.Probability

/-- The two signals record which state occurred. -/
def signals (state signal : Bool) : ℝ := if state = signal then 1 else 0

/-- Selecting the indicated state makes its own signal equal one with certainty. -/
theorem each_signal_attainable (j : Bool) :
    ∃ μ : FinDist Bool, μ.expect (fun t => signals t j) = 1 := by
  exact ⟨FinDist.pure j, by simp [FinDist.expect_pure, signals]⟩

/-- A report assigning mean one to both signals violates the unit-weight score inequality. -/
theorem joint_report_infeasible : ¬ FiniteMixture.IsMixture signals (fun _ => 1) := by
  intro h
  obtain ⟨state, bound⟩ := (FiniteMixture.isMixture_iff_forall_exists_dot_ge _ _).mp h (fun _ => 1)
  cases state <;> norm_num [dotProduct, signals, Fintype.sum_bool] at bound

end MathEconLib.Examples.Probability.ComplementarySignals
