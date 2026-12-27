/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib.Probability.FinDist.RewardCovariance
import MathEconLibTest.Probability.FinDistRewardVariance
import Mathlib.Tactic.NormNum

/-! # Signed hedges and equal daily risks -/

open MathEconLib.Probability FinDist RewardVarianceTest

example : rewardCov FinDist.uniform iid pay pay = 1 ∧
    rewardCov FinDist.uniform RewardVarianceTest.flip
      (fun i ↦ pay i / 2) (fun i ↦ pay i / 2) = 0 := by
  constructor
  · norm_num [rewardCov, surprise, iid, expect_eq_sum, Fintype.sum_bool, uniform_pmf, pay]
  · simp [rewardCov, surprise, RewardVarianceTest.flip, expect_pure, expect_const]

example (μ : FinDist Bool) (P : Bool → FinDist Bool) (v : Bool → ℝ) :
    let x : Bool → ℝ := fun i ↦ if i then 1 else -1
    (∑ a, ∑ b, x a * x b * rewardCov μ P v v) = 0 := by
  intro x
  apply (rewardCov_zero_iff μ P (fun _ : Bool ↦ v) x).2
  intros
  simp [x]
