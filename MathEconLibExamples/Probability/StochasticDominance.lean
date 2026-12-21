/-
Copyright (c) 2026 Jingyuan Li, Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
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

/-! ### Weighted association with signed payoffs

For `low`, the increasing payoffs `shiftedUtility` and `outcome` have means
−1/2 and 1/2, respectively, and their product has expectation zero. Their
covariance is therefore 1/4, even though the first payoff can be negative and
the third outcome has zero probability. -/

/-- Apply the weighted association inequality to the signed payoff and the outcome. -/
theorem low_expect_mul_ge_mul_expect :
    low.expect shiftedUtility * low.expect outcome ≤
      low.expect (fun i ↦ shiftedUtility i * outcome i) :=
  low.mul_expect_le_expect_mul_of_monotone monotone_shiftedUtility monotone_outcome

/-- The exact covariance gap for the worked lottery is positive. -/
theorem low_association_gap :
    low.expect (fun i ↦ shiftedUtility i * outcome i) -
      low.expect shiftedUtility * low.expect outcome = 1 / 4 := by
  rw [expect_low_shiftedUtility]
  norm_num [low, half, FinDist.expect_mixture, FinDist.expect_pure, shiftedUtility, outcome]

/-! ### Likelihood-ratio order: support changes and the strictness of the implication -/

/-- The existing low/high fixture satisfies the cross-product criterion despite changing support. -/
theorem low_likelihoodRatio_high : LikelihoodRatioLEOn low.pmf high.pmf := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> norm_num at hab
  all_goals norm_num [low, high, half, ← FinDist.pmf_eq_coe, FinDist.mixture_pmf,
    FinDist.pure_pmf]

/-- Application of the shared algebra and finite dominance bridge to the existing fixture. -/
theorem low_stochasticLE_high_of_likelihoodRatio :
    StochasticLE low.toMeasure high.toMeasure :=
  FinDist.stochasticLE_toMeasure_of_likelihoodRatioLE low_likelihoodRatio_high

/-- The cross-product comparison also works for disjoint supports. -/
theorem pure_zero_likelihoodRatio_pure_two :
    LikelihoodRatioLEOn (FinDist.pure (0 : Fin 3)).pmf (FinDist.pure (2 : Fin 3)).pmf := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> norm_num at hab
  all_goals norm_num [FinDist.pure_pmf, ← FinDist.pmf_eq_coe]

theorem pure_zero_stochasticLE_pure_two_of_likelihoodRatio :
    StochasticLE (FinDist.pure (0 : Fin 3)).toMeasure (FinDist.pure (2 : Fin 3)).toMeasure :=
  FinDist.stochasticLE_toMeasure_of_likelihoodRatioLE pure_zero_likelihoodRatio_pure_two

/-- Masses (1/4, 1/2, 1/4). -/
noncomputable def fullLow : FinDist (Fin 3) := FinDist.mixture half low high

/-- Masses (1/4, 1/4, 1/2), moving mass from the middle to the top. -/
noncomputable def fullHigh : FinDist (Fin 3) := FinDist.mixture half low (FinDist.pure 2)

theorem fullSupport : (∀ i, 0 < fullLow.pmf i) ∧ (∀ i, 0 < fullHigh.pmf i) := by
  constructor <;> intro i <;> fin_cases i <;>
    norm_num [fullLow, fullHigh, low, high, half, ← FinDist.pmf_eq_coe,
      FinDist.mixture_pmf, FinDist.pure_pmf]

theorem fullLow_stochasticLE_fullHigh : StochasticLE fullLow.toMeasure fullHigh.toMeasure := by
  apply FinDist.stochasticLE_toMeasure_mixture half
  · exact FinDist.stochasticLE_toMeasure_iff_expect_le.mpr (fun _ _ => le_rfl)
  · rw [FinDist.stochasticLE_toMeasure_iff_expect_le]
    intro u hu
    simp [high, half, FinDist.expect_mixture, FinDist.expect_pure, smul_eq_mul]
    linarith [hu (show (1 : Fin 3) ≤ 2 by decide)]

/-- FOSD does not imply likelihood-ratio order, even with full support. -/
theorem fullLow_not_likelihoodRatio_fullHigh :
    ¬ LikelihoodRatioLEOn fullLow.pmf fullHigh.pmf := by
  intro h
  have h01 := h (show (0 : Fin 3) ≤ 1 by decide)
  norm_num [fullLow, fullHigh, low, high, half, ← FinDist.pmf_eq_coe,
    FinDist.mixture_pmf, FinDist.pure_pmf] at h01

end MathEconLib.Probability.StochasticDominanceExamples
