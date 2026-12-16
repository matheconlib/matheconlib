/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Decision.LawCertaintyEquivalentDominance
public import MathEconLib.Probability.FinDist.StochasticDominance
public import MathEconLibExamples.Decision.LawCertaintyEquivalent

/-!
# Certainty equivalents of a sure payoff and a dominating lottery

For square-root utility on nonnegative wealth, the certainty equivalent of the sure payoff `1`
is at most the certainty equivalent of the fair lottery on payoffs `1` and `4`. The two lotteries
have different label types.
-/

@[expose] public section

open MeasureTheory Set MathEconLib.Probability

namespace MathEconLib.Decision.LawCertaintyEquivalentDominanceExamples

open CertaintyEquivalentExamples (coin)

private theorem pure_one_stochasticLE_coin :
    StochasticLE ((FinDist.pure ()).outcomeLaw (fun _ ↦ 1) : Measure ℝ)
      (coin.outcomeLaw ![1, 4] : Measure ℝ) := by
  apply (FinDist.stochasticLE_outcomeLaw_iff_expect_le _ _ _ _).mpr
  intro u hu
  norm_num [FinDist.expect_pure, coin, FinDist.expect_eq_sum, Fin.sum_univ_two]
  linarith [hu (show (1 : ℝ) ≤ 4 by norm_num)]

/-- Under square-root utility, the certainty equivalent of the sure payoff `1` is at most the
certainty equivalent `9/4` of the fair lottery on `1` and `4`. -/
theorem pure_one_certaintyEquivalent_le_coin : (1 : ℝ) ≤ 9 / 4 := by
  have hc : IsCertaintyEquivalent Real.sqrt (Ici 0) (FinDist.pure ()) (fun _ ↦ 1) 1 :=
    ⟨by norm_num, by simp [FinDist.expect_pure]⟩
  exact (isLawCertaintyEquivalent_outcomeLaw_iff.mpr hc).le_of_stochasticLE
    pure_one_stochasticLE_coin Real.sqrt_monotone Real.strictMonoOn_sqrt
    LawCertaintyEquivalentExamples.coin_isLawCertaintyEquivalent

end MathEconLib.Decision.LawCertaintyEquivalentDominanceExamples
