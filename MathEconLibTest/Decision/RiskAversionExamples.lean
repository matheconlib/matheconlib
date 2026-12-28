/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
import MathEconLibExamples.Decision.RiskAversion
import MathEconLibExamples.Decision.BundleRiskAversion

/-!
# Monetary and bundle risk-aversion regressions

Import the worked developments rather than repeat their proofs. The monetary clients retain their
scalar signatures, and the bundle client exercises the same general risk-aversion interface.
-/

open MathEconLib.Probability MathEconLib.Decision

namespace MathEconLibTest.Decision.RiskAversionExamples

example : (3 / 2 : ℝ) ≤ Real.sqrt (5 / 2) := RiskAversionExamples.coin_sqrt_le

example :
    (FinDist.pure (0 : Fin 2)).expect (Real.sqrt ∘ ![4, -5]) ≤
      Real.sqrt ((FinDist.pure (0 : Fin 2)).expect ![4, -5]) :=
  RiskAversionExamples.zero_prob_outside_domain

example : LotteryRiskAverse (fun _ : ℝ ↦ (0 : ℝ)) {0, 1} ∧
    ¬ ConcaveOn ℝ ({0, 1} : Set ℝ) (fun _ : ℝ ↦ (0 : ℝ)) :=
  RiskAversionExamples.constant_pair_riskAverse_not_concaveOn

-- F1 still compares utility at the mean when a nonconvex domain excludes that mean.
example : ¬ LotteryRiskAverse (fun t : ℝ ↦ if t = 1 / 2 then -1 else 0) {0, 1} := by
  intro hu
  have h := hu (Fin 2) (FinDist.uniform : FinDist (Fin 2)) ![0, 1] (by
    intro a _
    fin_cases a <;> simp)
  norm_num [FinDist.expect_eq_sum, Fin.sum_univ_two] at h

open BundleRiskAversionExamples

example : ConcaveOn ℝ domain utility := concaveOn_utility

example : LotteryRiskAverse utility domain := lotteryRiskAverse_utility

example : (∀ a, coinOutcomes a ∈ domain) ∧
    (FinDist.uniform : FinDist (Fin 2)).expect coinOutcomes = ![1 / 2, 1 / 2] ∧
    (FinDist.uniform : FinDist (Fin 2)).expect (utility ∘ coinOutcomes) = 3 / 4 ∧
    utility ((FinDist.uniform : FinDist (Fin 2)).expect coinOutcomes) = 1 :=
  ⟨coin_supported, coin_mean, coin_expected_utility, coin_mean_utility⟩

example : (3 / 4 : ℝ) ≤ 1 := coin_comparison

-- A null-weight bundle may violate the domain bounds without invalidating risk aversion.
example :
    (FinDist.pure (0 : Fin 2)).expect (utility ∘ ![![1, 0], ![-1, 2]]) ≤
      utility ((FinDist.pure (0 : Fin 2)).expect ![![1, 0], ![-1, 2]]) := by
  apply lotteryRiskAverse_utility.expect_comp_le
  intro a ha
  fin_cases a
  · exact coin_supported 0
  · simp at ha

end MathEconLibTest.Decision.RiskAversionExamples
