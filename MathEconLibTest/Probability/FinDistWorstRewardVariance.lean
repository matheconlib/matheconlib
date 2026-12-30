/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib.Probability.FinDist.WorstRewardVariance
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Tests for the worst variance of stationary Markov rewards

A desk earns a bonus between zero and one that depends on a market state. Three equally likely
states and gap one half give a worst long-run variance of `2 / 3` per period, so three times
the independent benchmark `2 / 9`. The deterministic cycle on the same states has a larger gap
and no long-run variance at all, which shows that the gap, and not randomness alone, matters.
-/

-- This regression-only module intentionally exports no declarations.
set_option linter.privateModule false

open MathEconLib.Probability FinDist Filter Topology
open MathEconLib.Probability.FinDist.WorstRewardVariance

/-- Three equally likely states: the best set holds one of them. -/
example : splitVariance (uniform (α := Fin 3)) = 2 / 9 := by
  rw [splitVariance_uniform]
  norm_num

/-- An even number of equally likely states reaches the universal bound. -/
example : splitVariance (uniform (α := Fin 4)) = 1 / 4 := by
  rw [splitVariance_uniform]
  norm_num

/-- With gap one half, the worst long-run variance on three equally likely states is `2 / 3`. -/
example : IsGreatest {L | ∃ (P : Fin 3 → FinDist (Fin 3)) (r : Fin 3 → ℝ),
      finMixture uniform P = uniform ∧ HasGap uniform P (1 / 2) ∧ (∀ i, 0 ≤ r i ∧ r i ≤ 1) ∧
      Tendsto (fun n : ℕ ↦ cumulativeVariance uniform P r n / n) atTop (𝓝 L)} (2 / 3) := by
  have h := isGreatest_longRunVariance (μ := uniform (α := Fin 3)) (g := 1 / 2)
    (fun i ↦ by rw [uniform_pmf]; norm_num) (by norm_num) (fun i ↦ by rw [uniform_pmf]; norm_num)
  rw [splitVariance_uniform] at h
  norm_num at h ⊢
  exact h

/-- Over two periods the worst variance with gap one half is three times the one-period one. -/
example (n : ℕ) (hn : n = 2) : 2 * fejerSum (1 - 1 / 2) n - n = 3 := by
  subst hn
  norm_num [fejerSum]

/-- A gap above `3 / 2` is impossible on three equally likely states. -/
example : ¬ ∃ P : Fin 3 → FinDist (Fin 3), finMixture uniform P = uniform ∧
    HasGap uniform P 2 := by
  rw [exists_hasGap_iff (fun i ↦ by rw [uniform_pmf]; norm_num) (by norm_num)]
  intro h
  have := h 0
  rw [uniform_pmf] at this
  norm_num at this

/-- The one-sided gap allows a transition whose norm on centered functions is one: the
three-state cycle is a permutation and still has gap `3 / 2`. -/
example : HasGap (uniform (α := Fin 3)) (fun i ↦ FinDist.pure (i + 1)) (3 / 2) := by
  intro v hv
  simp only [expect_eq_sum, uniform_pmf, Fin.sum_univ_three, smul_eq_mul, pure_pmf] at hv ⊢
  norm_num at hv ⊢
  have e : v 2 = -v 0 - v 1 := by linarith
  rw [e]
  nlinarith

section PublicAPI

variable {α : Type*} [Fintype α] {μ : FinDist α} {P : α → FinDist α} {g : ℝ}

example (hμ : finMixture μ P = μ) (hg : HasGap μ P g) (h1 : g ≤ 1) (r : α → ℝ) (n : ℕ) :
    cumulativeVariance μ P r n ≤ (2 * fejerSum (1 - g) n - n) * onePeriodVariance μ r :=
  cumulativeVariance_le hμ hg h1 r n

example (h0 : 0 ≤ g) (h1 : g ≤ 1) (n : ℕ) :
    IsGreatest {x | ∃ (P : α → FinDist α) (r : α → ℝ), finMixture μ P = μ ∧ HasGap μ P g ∧
        (∀ i, 0 ≤ r i ∧ r i ≤ 1) ∧ x = cumulativeVariance μ P r n}
      ((2 * fejerSum (1 - g) n - n) * splitVariance μ) :=
  isGreatest_cumulativeVariance μ h0 h1 n

example (pos : ∀ i, 0 < μ.pmf i) (g0 : 0 < g) (h : ∀ i, g * (1 - μ.pmf i) ≤ 1) :
    IsGreatest {L | ∃ (P : α → FinDist α) (r : α → ℝ), finMixture μ P = μ ∧ HasGap μ P g ∧
        (∀ i, 0 ≤ r i ∧ r i ≤ 1) ∧
        Tendsto (fun n : ℕ ↦ cumulativeVariance μ P r n / n) atTop (𝓝 L)}
      ((2 - g) / g * splitVariance μ) :=
  isGreatest_longRunVariance pos g0 h

end PublicAPI
