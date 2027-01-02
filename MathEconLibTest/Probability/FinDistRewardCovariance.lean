/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib.Probability.FinDist.Map
import MathEconLib.Probability.FinDist.RewardCovariance
import MathEconLibTest.Probability.FinDistRewardVariance
import Mathlib.Tactic.NormNum

/-! # Signed hedges and equal daily risks -/
set_option linter.privateModule false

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

namespace RewardCovarianceTest

private noncomputable def law : FinDist (Option Bool) :=
  (FinDist.uniform : FinDist Bool).map some

private def shiftedPay (shift offSupport : ℝ) : Option Bool → ℝ
  | none => offSupport
  | some i => pay i + shift

-- Both potentials change on the supported states and at the zero-mass state.
example :
    rewardCov law (fun _ ↦ law) (shiftedPay 2 17) (shiftedPay (-3) 29) = 1 := by
  have hzero : law.pmf none = 0 := by
    rw [pmf_eq_coe, law, map_apply]
    simp
  have hexpect (shift offSupport : ℝ) : law.expect (shiftedPay shift offSupport) = shift := by
    simp only [law, expect_map, Function.comp_def]
    norm_num [shiftedPay, pay, expect_eq_sum, Fintype.sum_bool, uniform_pmf]
    ring
  have hsolution (shift offSupport : ℝ) (i : Option Bool) (hi : 0 < law.pmf i) :
      shiftedPay 0 0 i +
        (law.expect (shiftedPay shift offSupport) - shiftedPay shift offSupport i) = 0 := by
    cases i with
    | none =>
      rw [hzero] at hi
      exact (lt_irrefl 0 hi).elim
    | some i =>
      simp only [hexpect, shiftedPay, add_zero]
      ring
  rw [← rewardCov_eq (finMixture_const law law)
    (hsolution 0 0) (hsolution 0 0) (hsolution 2 17) (hsolution (-3) 29)]
  simp only [rewardCov, surprise, hexpect, sub_zero]
  simp only [law, expect_map, Function.comp_def]
  norm_num [shiftedPay, pay, expect_eq_sum, Fintype.sum_bool, uniform_pmf]

end RewardCovarianceTest
