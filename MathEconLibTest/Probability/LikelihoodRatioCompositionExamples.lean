/-
Copyright (c) 2026 Yoon-Jong Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoon-Jong Lee
-/
module

import MathEconLibExamples

/-!
# Regression checks for finite TP₂ composition worked examples

Imports `MathEconLibExamples.Probability.LikelihoodRatioComposition` through the
`MathEconLibExamples` umbrella without duplicating proofs.
-/

-- This module only contains `example`s, which are never public.
set_option linter.privateModule false

open MeasureTheory MathEconLib MathEconLib.Probability
open MathEconLibExamples.Probability.LikelihoodRatioComposition

namespace MathEconLibTest.Probability.LikelihoodRatioCompositionExamples

/-! ## Agreed BSC client (`1/4`, `3/4`, crossover `1/4`) -/

example : LikelihoodRatioLEOn mixedLow.pmf mixedHigh.pmf ∧
    mixedLow.expect highOutcomeBonus = 3 / 8 ∧
    mixedHigh.expect highOutcomeBonus = 5 / 8 :=
  ⟨mixedLow_likelihoodRatioLEOn_mixedHigh,
    expect_mixedLow_highOutcomeBonus, expect_mixedHigh_highOutcomeBonus⟩

example : StochasticLE mixedLow.toMeasure mixedHigh.toMeasure ∧
    (∀ u : Fin 2 → ℝ, Monotone u → mixedLow.expect u ≤ mixedHigh.expect u) ∧
    (∀ u : Fin 2 → ℝ, Monotone u → Monotone (fun i ↦ (mixedRows i).expect u)) :=
  ⟨mixedLow_stochasticLE_mixedHigh, fun _ hu ↦ expect_mixedLow_le_mixedHigh hu,
    monotone_expect_mixedRows⟩

/-! ## All four boundary cases -/

example : LikelihoodRatioLEOn (FinDist.finMixture zeroInput bscQuarter).pmf
      (FinDist.finMixture oneInput bscQuarter).pmf ∧
    LikelihoodRatioLEOn (FinDist.finMixture zeroInput (bscKernel 0)).pmf
      (FinDist.finMixture oneInput (bscKernel 0)).pmf :=
  ⟨endpoint_mixed_bscQuarter, endpoint_mixed_noiseless⟩

example : LikelihoodRatioLEOn (FinDist.finMixture lowZeroMid zeroMidKernel).pmf
      (FinDist.finMixture highZeroMid zeroMidKernel).pmf ∧
    (FinDist.finMixture lowZeroMid zeroMidKernel).pmf 1 = 0 ∧
    (FinDist.finMixture highZeroMid zeroMidKernel).pmf 1 = 0 :=
  ⟨zeroMid_mixed_likelihoodRatioLEOn, zeroMid_mixed_pmf_one.1, zeroMid_mixed_pmf_one.2⟩

example : (∀ i : Fin 4, ¬ (0 < lowDisjoint.pmf i ∧ 0 < highDisjoint.pmf i)) ∧
    LikelihoodRatioLEOn (FinDist.finMixture lowDisjoint blockDisjointKernel).pmf
      (FinDist.finMixture highDisjoint blockDisjointKernel).pmf :=
  ⟨lowDisjoint_highDisjoint_disjoint, disjoint_mixed_likelihoodRatioLEOn⟩

example : LikelihoodRatioLEOn (FinDist.finMixture tiedInput bscQuarter).pmf
      (FinDist.finMixture tiedInput bscQuarter).pmf ∧
    (FinDist.finMixture tiedInput bscQuarter).expect highOutcomeBonus = 1 / 2 :=
  ⟨tied_mixed_likelihoodRatioLEOn, tied_mixed_expect_highOutcomeBonus⟩

end MathEconLibTest.Probability.LikelihoodRatioCompositionExamples
