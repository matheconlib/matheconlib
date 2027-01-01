/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.CountTilt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-!
# Two-state risk sensitivity under count tilts

These are synthetic payoffs, not observed prices or portfolio advice.
The equal-weight baseline has mean one. A positive decreasing count tilt
can increase the mean arbitrarily close to two but cannot attain two.
A concrete finite weight already gives the exact value five thirds.
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability MathEconLib.Probability.FinDist.CountTilt

namespace MathEconLibExamples.CountTiltRiskSensitivity

/-- Two equally likely synthetic states. -/
def baseline : FinDist (Fin 2) :=
  ⟨fun _ ↦ 1/2, by intro i; norm_num, by norm_num [Fin.sum_univ_two]⟩

/-- The observed count distinguishes the two states. -/
def count (i : Fin 2) : ℕ := i.val

/-- Lower-count state pays two, the other pays zero. -/
def payoff (i : Fin 2) : ℝ := if i = 0 then 2 else 0

theorem baseline_mean : baseline.expect payoff = 1 := by
  norm_num [FinDist.expect_eq_sum, smul_eq_mul, baseline, payoff, Fin.sum_univ_two]

theorem prefix_zero_mass : prefixMass baseline count 0 = 1/2 := by
  norm_num [prefixMass, FinDist.probEvent_eq_sum_ite, baseline, count, Fin.sum_univ_two]
  rfl

theorem prefix_zero_mean : prefixMean baseline count payoff 0 = 2 := by
  have h := expect_restricted_eq_prefix baseline count payoff 0
  rw [prefix_zero_mass] at h
  have hl : baseline.expect (fun i ↦ if count i ≤ 0 then payoff i else 0) = 1 := by
    norm_num [FinDist.expect_eq_sum, smul_eq_mul, baseline, count, payoff, Fin.sum_univ_two]
  rw [hl] at h
  linarith only [h]

private theorem count_bound (i : Fin 2) : count i ≤ 1 :=
  Nat.le_of_lt_succ i.isLt

private theorem all_prefixes_le_two (j : ℕ) (hj : j ≤ 1) :
    prefixMean baseline count payoff j ≤ 2 := by
  interval_cases j
  · rw [prefix_zero_mean]
  · rw [prefixMean_full baseline count payoff count_bound, baseline_mean]
    norm_num

/-- The exact robust supremum is two, despite strict positivity of all weights. -/
theorem synthetic_risk_supremum : IsLUB (tiltValues baseline count payoff) 2 := by
  have hm : 0 < prefixMass baseline count 0 := by rw [prefix_zero_mass]; norm_num
  have hM : ∀ j ≤ 1, prefixMean baseline count payoff j ≤ prefixMean baseline count payoff 0 := by
    rw [prefix_zero_mean]
    exact all_prefixes_le_two
  simpa only [prefix_zero_mean] using
    isLUB_of_prefix_max baseline count payoff count_bound hm hM

/-- Every strictly positive admissible tilt gives strictly less than two. -/
theorem synthetic_unattained (w : ℕ → ℝ) (hw : Antitone w) (hp : ∀ j, 0 < w j) :
    tiltedExpectation baseline count payoff w < 2 :=
  tiltedExpectation_lt baseline count payoff w count_bound hw hp all_prefixes_le_two
    (by rw [baseline_mean]; norm_num)

/-- A finite admissible tilt gives exactly five thirds and has gap one third. -/
theorem synthetic_finite_tilt :
    tiltedExpectation baseline count payoff (prefixTilt 0 4) = 5/3 ∧
      2 - tiltedExpectation baseline count payoff (prefixTilt 0 4) = 1/3 := by
  rw [prefixTilt_value, baseline_mean, prefix_zero_mass, prefix_zero_mean]
  norm_num

/-- A zero-mass prefix falls back to the baseline and creates no extra bound. -/
theorem synthetic_null_prefix :
    prefixMass baseline (fun _ : Fin 2 ↦ 1) 0 = 0 ∧
      prefixMean baseline (fun _ : Fin 2 ↦ 1) payoff 0 = 1 := by
  have hz : prefixMass baseline (fun _ : Fin 2 ↦ 1) 0 = 0 := by
    norm_num [prefixMass, FinDist.probEvent_eq_sum_ite, Fin.sum_univ_two]
  refine ⟨hz, ?_⟩
  unfold prefixMean
  rw [baseline.conditionalOnOrSelf_eq_self_of_zero _ hz, baseline_mean]

end MathEconLibExamples.CountTiltRiskSensitivity
