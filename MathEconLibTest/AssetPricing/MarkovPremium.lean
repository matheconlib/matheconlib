/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLibExamples.AssetPricing.MarkovPremium
import Mathlib.Tactic.NormNum

/-! # Public interface checks for MarkovPremium -/

set_option linter.privateModule false

open MathEconLibExamples.PortfolioAllocation MathEconLib.Probability FinDist Filter Topology

variable {α : Type*} [Fintype α] (μ : FinDist α) (P : α → FinDist α)
  (T : ℝ) (v w : α → ℝ)

noncomputable example : ℝ := averagePremium μ P T v w

example :
    averagePremium μ P T v w = T⁻¹ * rewardCov μ P v w :=
  averagePremium_eq μ P T v w

variable {μ P v w} {c d : α → ℝ}

example (hμ : finMixture μ P = μ) {v' w' : α → ℝ}
    (hv : ∀ i, 0 < μ.pmf i → c i + ((P i).expect v - v i) = 0)
    (hw : ∀ i, 0 < μ.pmf i → d i + ((P i).expect w - w i) = 0)
    (hv' : ∀ i, 0 < μ.pmf i → c i + ((P i).expect v' - v' i) = 0)
    (hw' : ∀ i, 0 < μ.pmf i → d i + ((P i).expect w' - w' i) = 0) :
    averagePremium μ P T v w = averagePremium μ P T v' w' :=
  averagePremium_congr T hμ hv hw hv' hw'

example (hT : 0 < T) (hμ : finMixture μ P = μ)
    (hv : ∀ i, 0 < μ.pmf i → c i + ((P i).expect v - v i) = 0)
    (hw : ∀ i, 0 < μ.pmf i → d i + ((P i).expect w - w i) = 0) :
    Tendsto (fun n : ℕ ↦
      (rewardSecond μ P (c + d) n - rewardSecond μ P c n - rewardSecond μ P d n) /
        (2 * n)) atTop (𝓝 (T * averagePremium μ P T v w)) :=
  covariance_rate_eq_premium T hT hμ hv hw

/-- Two equiprobable next states, variance one and risk tolerance two. -/
example : averagePremium (FinDist.pure (0 : Fin 2)) (fun _ ↦ FinDist.uniform) 2
    ![0, 2] ![0, 2] = 1 / 2 := by
  rw [averagePremium_eq]
  norm_num [rewardCov, surprise, FinDist.expect, FinDist.uniform_pmf, FinDist.pure,
    smul_eq_mul, Fin.sum_univ_two]
