/-
Copyright (c) 2026 Bradford Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bradford Cowgill
-/
module

public import MathEconLib.Probability.FinDist.MonotoneTransition
public import MathEconLibExamples.Probability.StochasticDominance

/-!
# Employment composition and next-period earnings

Two populations share the same conditional earnings distributions. An unemployed household
draws from Jingyuan Li's `low` lottery and an employed household from the `high` lottery.
Increasing the employed share from one quarter to three quarters raises the next-period
earnings distribution in first-order stochastic dominance.
-/

@[expose] public section

open MeasureTheory

namespace MathEconLib.Probability.EmploymentEarningsExamples

open FinDist StochasticDominanceExamples

/-- The initial law with employed share one quarter. State zero is unemployment. -/
noncomputable def lowEmployment : FinDist (Fin 2) := mixture quarter (pure 1) (pure 0)

/-- The initial law with employed share three quarters. -/
noncomputable def highEmployment : FinDist (Fin 2) := mixture quarter (pure 0) (pure 1)

/-- The conditional law on the three ordered earnings brackets. -/
noncomputable def earningsRow (i : Fin 2) : FinDist (Fin 3) :=
  if i = 0 then low else high

theorem lowEmployment_stochasticLE_highEmployment :
    StochasticLE lowEmployment.toMeasure highEmployment.toMeasure := by
  rw [stochasticLE_toMeasure_iff_expect_le]
  intro u hu
  have h := hu (show (0 : Fin 2) ≤ 1 by decide)
  simp only [lowEmployment, highEmployment, expect_mixture, expect_pure, smul_eq_mul]
  norm_num [quarter]
  linarith

theorem earningsRow_stochasticallyIncreasing {i j : Fin 2} (hij : i ≤ j) :
    StochasticLE (earningsRow i).toMeasure (earningsRow j).toMeasure := by
  by_cases hi : i = 0
  · by_cases hj : j = 0
    · simpa [earningsRow, hi, hj] using StochasticLE.refl low.toMeasure
    · simpa [earningsRow, hi, hj] using low_stochasticLE_high
  · have hj : j ≠ 0 := by omega
    simpa [earningsRow, hi, hj] using StochasticLE.refl high.toMeasure

/-- Holding the conditional earnings laws fixed, a larger employed share raises earnings
in first-order stochastic dominance. -/
theorem earnings_stochasticLE :
    StochasticLE (finMixture lowEmployment earningsRow).toMeasure
      (finMixture highEmployment earningsRow).toMeasure :=
  stochasticLE_toMeasure_finMixture_of_monotone lowEmployment_stochasticLE_highEmployment
    earningsRow fun _ _ ↦ earningsRow_stochasticallyIncreasing

/-- The probability of at least middle earnings rises from five eighths to seven eighths. -/
theorem probEvent_middle :
    (finMixture lowEmployment earningsRow).probEvent (Set.Ici (1 : Fin 3)) = 5 / 8 ∧
      (finMixture highEmployment earningsRow).probEvent (Set.Ici (1 : Fin 3)) = 7 / 8 := by
  constructor <;>
    norm_num [probEvent_eq_sum_ite, Set.mem_Ici, ← pmf_eq_coe, Fin.sum_univ_succ,
      finMixture_pmf, lowEmployment, highEmployment, earningsRow, low, high, half, quarter,
      mixture_pmf, pure_pmf]

/-- The probability of high earnings rises from one eighth to three eighths. -/
theorem probEvent_high :
    (finMixture lowEmployment earningsRow).probEvent (Set.Ici (2 : Fin 3)) = 1 / 8 ∧
      (finMixture highEmployment earningsRow).probEvent (Set.Ici (2 : Fin 3)) = 3 / 8 := by
  constructor <;>
    norm_num [probEvent_eq_sum_ite, Set.mem_Ici, ← pmf_eq_coe, Fin.sum_univ_succ,
      finMixture_pmf, lowEmployment, highEmployment, earningsRow, low, high, half, quarter,
      mixture_pmf, pure_pmf]

end MathEconLib.Probability.EmploymentEarningsExamples
