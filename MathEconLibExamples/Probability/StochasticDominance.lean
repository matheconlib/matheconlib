/-
Copyright (c) 2026 Jingyuan Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Authors: Jingyuan Li, Sven Hardy Benson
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

/-! ### A closed-tail check at cutoff `0`

The finite CDF corollary compares closed lower rays. At cutoff `0`, `low` puts its atom at `0`
inside `Iic 0`, so the closed ray has mass `1/2` under `low` and `0` under `high`. Both lotteries
give the open ray `Iio 0` mass zero, so only the closed ray sees the atom at the cutoff. -/

/-- Under `low`, the closed lower ray at `0` has mass `1/2`. -/
theorem low_probEvent_Iic_zero : low.probEvent (Set.Iic 0) = 1 / 2 := by
  simp [FinDist.probEvent_eq_sum_ite, low, half, ← FinDist.pmf_eq_coe, FinDist.mixture_pmf,
    FinDist.pure_pmf]

/-- Under `high`, the closed lower ray at `0` has mass `0`. -/
theorem high_probEvent_Iic_zero : high.probEvent (Set.Iic 0) = 0 := by
  simp [FinDist.probEvent_eq_sum_ite, high, half, ← FinDist.pmf_eq_coe, FinDist.mixture_pmf,
    FinDist.pure_pmf]

/-- Both lotteries give the open lower ray at `0` mass zero. -/
theorem probEvent_Iio_zero :
    low.probEvent (Set.Iio 0) = 0 ∧ high.probEvent (Set.Iio 0) = 0 :=
  ⟨by simp [FinDist.probEvent_eq_sum_ite], by simp [FinDist.probEvent_eq_sum_ite]⟩

/-- **Checked application.** The finite CDF corollary gives the closed-ray comparison at `0` in
the direction `high ≤ low`. -/
theorem high_probEvent_Iic_zero_le_low :
    high.probEvent (Set.Iic 0) ≤ low.probEvent (Set.Iic 0) :=
  FinDist.stochasticLE_toMeasure_iff_probEvent_Iic_le.1 low_stochasticLE_high 0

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

/-! ### Monotone reweighting with a zero-mass outcome

The prior `low` assigns mass one half to both 0 and 1 and zero to 2. The increasing weights
0, 2, 4 give the posterior concentrated on 1. At the absent outcome 2 the weight is immaterial;
the theorem avoids dividing by its zero prior mass. -/

/-- A concrete monotone likelihood reweighting, including a null prior outcome. -/
theorem low_stochasticLE_pure_one_of_tilt :
    StochasticLE low.toMeasure (FinDist.pure (1 : Fin 3)).toMeasure := by
  apply FinDist.stochasticLE_toMeasure_of_monotone_pmf_mul (fun i ↦ 2 * outcome i)
  · intro a b hab
    exact mul_le_mul_of_nonneg_left (monotone_outcome hab) (by norm_num)
  · intro i
    fin_cases i <;>
      norm_num [low, half, outcome, ← FinDist.pmf_eq_coe, FinDist.mixture_pmf,
        FinDist.pure_pmf]

/-- Applying the new dominance theorem to signed utility. -/
theorem expect_low_le_pure_one_shiftedUtility :
    low.expect shiftedUtility ≤ (FinDist.pure (1 : Fin 3)).expect shiftedUtility :=
  FinDist.stochasticLE_toMeasure_iff_expect_le.1 low_stochasticLE_pure_one_of_tilt _
    monotone_shiftedUtility

/-! ### Why monotonicity matters

The same prior can instead be tilted toward the low outcome by nonnegative weights
2, 0, 0. The resulting masses still sum to one, but the higher-utility comparison
fails: the sure outcome 0 has signed utility −1 instead of the prior's −1/2. -/

/-- Normalized nonnegative reweighting alone does not imply upward stochastic dominance. -/
theorem nonmonotone_tilt_not_stochasticLE :
    (∀ i : Fin 3, (FinDist.pure (0 : Fin 3)).pmf i =
      low.pmf i * (if i = 0 then 2 else 0 : ℝ)) ∧
      ¬ StochasticLE low.toMeasure (FinDist.pure (0 : Fin 3)).toMeasure := by
  constructor
  · intro i
    fin_cases i <;>
      norm_num [low, half, ← FinDist.pmf_eq_coe, FinDist.mixture_pmf, FinDist.pure_pmf]
  · intro h
    have hle := FinDist.stochasticLE_toMeasure_iff_expect_le.1 h _ monotone_shiftedUtility
    rw [FinDist.expect_pure, expect_low_shiftedUtility] at hle
    norm_num [shiftedUtility] at hle

/-! ### Likelihood-ratio dominance without absolute continuity

The lotteries `low` and `high` have respective masses (1/2, 1/2, 0) and (0, 1/2, 1/2).
The new cross-product criterion proves dominance even though no multiplication of
`low`'s masses can create the positive mass at outcome 2. -/

/-- The cross-product likelihood-ratio condition proves dominance with changing support. -/
theorem low_stochasticLE_high_of_cross_mul :
    StochasticLE low.toMeasure high.toMeasure := by
  apply FinDist.stochasticLE_toMeasure_of_pmf_cross_mul
  intro a b hab
  fin_cases a <;> fin_cases b <;>
    norm_num [low, high, half, ← FinDist.pmf_eq_coe, FinDist.mixture_pmf,
      FinDist.pure_pmf] at hab ⊢

/-- No finite reweighting of the original masses can produce the new lottery. -/
theorem not_exists_low_reweight_high :
    ¬ ∃ w : Fin 3 → ℝ, ∀ i, high.pmf i = low.pmf i * w i := by
  rintro ⟨w, hw⟩
  have h := hw (2 : Fin 3)
  norm_num [low, high, half, ← FinDist.pmf_eq_coe, FinDist.mixture_pmf,
    FinDist.pure_pmf] at h

end MathEconLib.Probability.StochasticDominanceExamples
