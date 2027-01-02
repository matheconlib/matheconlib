/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Decision.ProportionalGain
import Mathlib.Tactic.NormNum

/-!
# Proportional consumption gains for two utilities

The logarithmic utility gain is constant. With negative reciprocal utility the gain
strictly decreases between consumption one and two, even though utility is increasing.
Examples motivated by Robert Kirkby's LeanEconomics, Analysis/RelativeRiskAversion.lean
(revision d349b23e).
-/

public section

namespace MathEconLib.Decision.ProportionalGainExamples

/-- A proportional increase has exactly the same log gain at every positive baseline. -/
theorem log_gain {a k : ℝ} (ha : 0 < a) (hk : 0 < k) :
    Real.log (k * a) - Real.log a = Real.log k := by
  rw [Real.log_mul hk.ne' ha.ne', add_sub_cancel_right]

/-- Doubling consumption gives strictly less at the higher baseline for negative reciprocal
utility. The general comparison therefore rules out convexity in log consumption. -/
theorem reciprocal_fails :
    ¬ ConvexOn ℝ Set.univ (fun x => -1 / Real.exp x) := by
  intro h
  have gain := utilityGain_le_of_logConsumption_convex (u := fun c => -1 / c) h
    (a := 1) (b := 2) (k := 2) (by norm_num) (by norm_num) (by norm_num)
  norm_num at gain

end MathEconLib.Decision.ProportionalGainExamples
