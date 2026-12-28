/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Decision.RiskAversion
public import Mathlib.Analysis.Convex.Mul

/-!
# Risk aversion over two-good bundles

On the consumption region `[0, 1]²`, the utility
`u(q₁, q₂) = q₁ + q₂ - (q₁ - q₂)² / 4` penalizes imbalance between the two goods.
Its joint concavity gives risk aversion through the same theorem used by the monetary examples.

The fair lottery between `(1, 0)` and `(0, 1)` has expected utility `3/4`. Its mean is the balanced
bundle `(1/2, 1/2)`, whose utility is `1`. The comparison is obtained by applying the general
risk-aversion theorem and computing both sides independently.
-/

@[expose] public section

open MathEconLib.Probability MathEconLib.Decision

namespace MathEconLib.Decision.BundleRiskAversionExamples

/-- Feasible bundles containing between zero and one unit of each good. -/
def domain : Set (Fin 2 → ℝ) := Set.Icc 0 1

/-- Total consumption less a quadratic penalty for imbalance between goods. -/
noncomputable def utility (q : Fin 2 → ℝ) : ℝ := q 0 + q 1 - (q 0 - q 1) ^ 2 / 4

/-- Joint concavity follows from a linear total and a convex squared linear imbalance. -/
theorem concaveOn_utility : ConcaveOn ℝ domain utility := by
  let first : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 0
  let second : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 1
  have hsquare : ConvexOn ℝ Set.univ (fun q : Fin 2 → ℝ ↦ (q 0 - q 1) ^ 2) := by
    simpa [first, second, Function.comp_def] using
      (even_two.convexOn_pow (𝕜 := ℝ)).comp_linearMap (first - second)
  have htotal := (first + second).concaveOn (convex_univ : Convex ℝ Set.univ)
  have hpenalty := hsquare.smul (c := (1 / 4 : ℝ)) (by norm_num)
  have hu : ConcaveOn ℝ Set.univ utility := by
    convert htotal.sub hpenalty using 1
    funext q
    change q 0 + q 1 - (q 0 - q 1) ^ 2 / 4 =
      q 0 + q 1 - (1 / 4 : ℝ) * (q 0 - q 1) ^ 2
    ring
  exact hu.subset (Set.subset_univ _) (convex_Icc _ _)

/-- The general concavity theorem gives risk aversion for this bundle utility. -/
theorem lotteryRiskAverse_utility : LotteryRiskAverse utility domain :=
  lotteryRiskAverse_of_concaveOn concaveOn_utility

/-- The lottery allocates one unit of either the first or the second good. -/
def coinOutcomes : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]

/-- Both lottery outcomes lie in the consumption region. -/
theorem coin_supported (a : Fin 2) : coinOutcomes a ∈ domain := by
  constructor <;> intro i <;> fin_cases a <;> fin_cases i <;> norm_num [coinOutcomes]

/-- The mean allocation gives half a unit of each good. -/
theorem coin_mean : (FinDist.uniform : FinDist (Fin 2)).expect coinOutcomes = ![1 / 2, 1 / 2] := by
  ext i
  fin_cases i <;> norm_num [FinDist.expect_eq_sum, Fin.sum_univ_two, coinOutcomes]

/-- Each unbalanced outcome gives utility `3/4`, so the lottery does too in expectation. -/
theorem coin_expected_utility :
    (FinDist.uniform : FinDist (Fin 2)).expect (utility ∘ coinOutcomes) = 3 / 4 := by
  norm_num [FinDist.expect_eq_sum, Fin.sum_univ_two, utility, coinOutcomes]

/-- The balanced mean bundle has utility `1`. -/
theorem coin_mean_utility :
    utility ((FinDist.uniform : FinDist (Fin 2)).expect coinOutcomes) = 1 := by
  rw [coin_mean]
  norm_num [utility]

/-- Applying the general risk-aversion interface gives the numerical utility comparison. -/
theorem coin_comparison : (3 / 4 : ℝ) ≤ 1 := by
  have h := lotteryRiskAverse_utility.expect_comp_le FinDist.uniform coinOutcomes
    (fun a _ ↦ coin_supported a)
  rwa [coin_expected_utility, coin_mean_utility] at h

end MathEconLib.Decision.BundleRiskAversionExamples
