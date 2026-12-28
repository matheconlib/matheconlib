/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.RewardCovariance
public import MathEconLibExamples.AssetPricing.EndogenousStatePrices
import Mathlib.Tactic.Ring

/-!
# Pricing Markov reward risk

In state i the market and asset pay their next-state Poisson potentials.
Apply the finite mean–variance pricing rule separately in each state with
common risk tolerance T. The stationary average expected excess payoff is
the long-run covariance rate of the underlying centered rewards divided by T.
This is a conditional pricing rule, with no claim about dynamic clearing.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.PortfolioAllocation

open MathEconLib.Probability FinDist Filter Topology

variable {α : Type*} [Fintype α] (μ : FinDist α) (P : α → FinDist α)
  (T : ℝ) (v w : α → ℝ)

/-- Expected payoff less its conditional price, averaged over initial states. -/
def averagePremium : ℝ :=
  μ.expect fun i ↦ (P i).expect w - equilibriumPrice (P i) T v w

/-- The covariance charge is the cross moment of the two innovations. -/
theorem averagePremium_eq :
    averagePremium μ P T v w = T⁻¹ * rewardCov μ P v w := by
  change _ = T⁻¹ • rewardCov μ P v w
  unfold rewardCov
  rw [← expect_smul]
  unfold averagePremium
  congr 1
  funext i
  simp only [Pi.smul_apply, smul_eq_mul]
  change mean (P i) w - (mean (P i) w - T⁻¹ * cov (P i) v w) = _
  rw [sub_sub_cancel]
  congr 1
  let p := P i
  have e : (fun j ↦ surprise P v i j * surprise P w i j) =
      v * w - mean p v • w - mean p w • v + (fun _ ↦ mean p v * mean p w) := by
    funext j
    simp only [surprise, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    change (v j - mean p v) * (w j - mean p w) = _
    ring
  rw [e]
  change mean p (v * w) - mean p v * mean p w = mean p _
  rw [map_add, map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    show mean p (fun _ ↦ mean p v * mean p w) = _ from p.expect_const _]
  ring

variable {μ P v w} {c d : α → ℝ}

/-- Any supported Poisson solutions for the same rewards give the same premium. -/
theorem averagePremium_congr (hμ : finMixture μ P = μ) {v' w' : α → ℝ}
    (hv : ∀ i, 0 < μ.pmf i → c i + ((P i).expect v - v i) = 0)
    (hw : ∀ i, 0 < μ.pmf i → d i + ((P i).expect w - w i) = 0)
    (hv' : ∀ i, 0 < μ.pmf i → c i + ((P i).expect v' - v' i) = 0)
    (hw' : ∀ i, 0 < μ.pmf i → d i + ((P i).expect w' - w' i) = 0) :
    averagePremium μ P T v w = averagePremium μ P T v' w' := by
  rw [averagePremium_eq, averagePremium_eq, rewardCov_eq hμ hv hw hv' hw']

/-- The normalized cross moment of cumulative centered rewards converges to the
average pricing premium times risk tolerance. -/
theorem covariance_rate_eq_premium (hT : 0 < T) (hμ : finMixture μ P = μ)
    (hv : ∀ i, 0 < μ.pmf i → c i + ((P i).expect v - v i) = 0)
    (hw : ∀ i, 0 < μ.pmf i → d i + ((P i).expect w - w i) = 0) :
    Tendsto (fun n : ℕ ↦
      (rewardSecond μ P (c + d) n - rewardSecond μ P c n - rewardSecond μ P d n) /
        (2 * n)) atTop (𝓝 (T * averagePremium μ P T v w)) := by
  rw [averagePremium_eq, mul_inv_cancel_left₀ hT.ne']
  exact reward_covariance_rate hμ hv hw

end MathEconLibExamples.PortfolioAllocation
