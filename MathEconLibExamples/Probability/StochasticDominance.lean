/-
Copyright (c) 2026 Jingyuan Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingyuan Li
-/
module

public import MathEconLib.Probability.FinDist.StochasticDominance

/-!
# First-order stochastic dominance for finite lotteries: worked examples

Checked applications of `FinDist.stochasticLE_toMeasure_iff_expect_le` on the outcomes
`0 < 1 < 2` of `Fin 3`:

* the equal mixture of `0` and `1` is stochastically below the equal mixture of `1` and `2`, so the
  signed utility `u i = i - 1` has a weakly larger expectation under the second lottery; the
  expectations are `-1/2` and `1/2`;
* the lottery with mass `1/4` at `0` and `3/4` at `2` has a higher mean than the sure outcome `1`,
  but the increasing utility `u i = min i 1` favors the sure outcome, so a higher mean does not
  imply dominance. The two lotteries are not comparable in either direction.
-/

@[expose] public section

open MeasureTheory

namespace MathEconLib.Probability.StochasticDominanceExamples

/-- The weight `1 / 2`. -/
noncomputable def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The weight `1 / 4`. -/
noncomputable def quarter : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩

/-- The equal mixture of the outcomes `0` and `1`. -/
noncomputable def low : FinDist (Fin 3) := FinDist.mixture half (FinDist.pure 0) (FinDist.pure 1)

/-- The equal mixture of the outcomes `1` and `2`. -/
noncomputable def high : FinDist (Fin 3) := FinDist.mixture half (FinDist.pure 1) (FinDist.pure 2)

/-- The equal mixture of `0` and `1` is stochastically below the equal mixture of `1` and `2`. -/
theorem low_stochasticLE_high : StochasticLE low.toMeasure high.toMeasure :=
  FinDist.stochasticLE_toMeasure_mixture half
    (FinDist.stochasticLE_toMeasure_pure_iff.2 (by decide))
    (FinDist.stochasticLE_toMeasure_pure_iff.2 (by decide))

/-! ### A signed utility -/

/-- The signed utility `u i = i - 1`. -/
def shiftedUtility (i : Fin 3) : ℝ := ((i : ℕ) : ℝ) - 1

theorem monotone_shiftedUtility : Monotone shiftedUtility := fun a b hab => by
  unfold shiftedUtility
  have : ((a : ℕ) : ℝ) ≤ ((b : ℕ) : ℝ) := by exact_mod_cast hab
  linarith

/-- **Checked application.** Expected signed utility is weakly higher under `high`. -/
theorem expect_low_le_expect_high :
    low.expect shiftedUtility ≤ high.expect shiftedUtility :=
  FinDist.stochasticLE_toMeasure_iff_expect_le.1 low_stochasticLE_high _ monotone_shiftedUtility

/-- Under `low`, expected signed utility is `-1/2`. -/
theorem expect_low_shiftedUtility : low.expect shiftedUtility = -1 / 2 := by
  simp [low, half, FinDist.expect_mixture, FinDist.expect_pure, shiftedUtility]
  norm_num

/-- Under `high`, expected signed utility is `1/2`. -/
theorem expect_high_shiftedUtility : high.expect shiftedUtility = 1 / 2 := by
  simp [high, half, FinDist.expect_mixture, FinDist.expect_pure, shiftedUtility]
  norm_num

/-! ### A higher mean does not imply dominance -/

/-- The lottery with mass `1/4` at `0` and `3/4` at `2`. -/
noncomputable def risky : FinDist (Fin 3) :=
  FinDist.mixture quarter (FinDist.pure 0) (FinDist.pure 2)

/-- The outcome itself, as a real number. -/
def outcome (i : Fin 3) : ℝ := ((i : ℕ) : ℝ)

/-- The capped utility `u i = min i 1`. -/
def cappedUtility (i : Fin 3) : ℝ := min ((i : ℕ) : ℝ) 1

theorem monotone_outcome : Monotone outcome := fun a b hab => by
  unfold outcome
  exact_mod_cast hab

theorem monotone_cappedUtility : Monotone cappedUtility := fun _ _ hab =>
  min_le_min_right 1 (monotone_outcome hab)

/-- The mean of `risky` is `3/2`. -/
theorem expect_risky_outcome : risky.expect outcome = 3 / 2 := by
  simp [risky, quarter, FinDist.expect_mixture, FinDist.expect_pure, outcome]
  norm_num

/-- Expected capped utility under `risky` is `3/4`. -/
theorem expect_risky_cappedUtility : risky.expect cappedUtility = 3 / 4 := by
  simp [risky, quarter, FinDist.expect_mixture, FinDist.expect_pure, cappedUtility]
  norm_num

/-- `risky` has a higher mean than the sure outcome `1`. -/
theorem expect_pure_one_lt_expect_risky :
    (FinDist.pure (1 : Fin 3)).expect outcome < risky.expect outcome := by
  rw [FinDist.expect_pure, expect_risky_outcome]
  norm_num [outcome]

/-- The sure outcome `1` is not stochastically below `risky`: the capped utility favors it. -/
theorem not_pure_one_stochasticLE_risky :
    ¬ StochasticLE (FinDist.pure (1 : Fin 3)).toMeasure risky.toMeasure := by
  intro h
  have hle := FinDist.stochasticLE_toMeasure_iff_expect_le.1 h _ monotone_cappedUtility
  rw [FinDist.expect_pure, expect_risky_cappedUtility] at hle
  norm_num [cappedUtility] at hle

/-- Nor is `risky` stochastically below the sure outcome `1`: its mean is higher. -/
theorem not_risky_stochasticLE_pure_one :
    ¬ StochasticLE risky.toMeasure (FinDist.pure (1 : Fin 3)).toMeasure := by
  intro h
  have hle := FinDist.stochasticLE_toMeasure_iff_expect_le.1 h _ monotone_outcome
  linarith [expect_pure_one_lt_expect_risky]

end MathEconLib.Probability.StochasticDominanceExamples
