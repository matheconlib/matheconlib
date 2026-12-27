/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLibExamples.AssetPricing.CovariancePricing
public import MathEconLibExamples.AssetPricing.TwoFundFrontier

/-!
# The minimum-variance frontier from a clearing market payoff

Investors share a finite law and can trade a common linear space of excess payoffs.
When their mean–variance demands clear, the market payoff is orthogonal to every
marketed displacement with mean zero. If the market payoff has positive variance,
a scaled market payoff minimizes variance at each target mean. The variance gap of
any competing payoff at that target equals the variance of its residual.
-/

@[expose] public section

namespace MathEconLibExamples.MarketFrontier

open MathEconLib MathEconLib.Preferences MathEconLib.Probability
open MathEconLibExamples.PortfolioAllocation

variable {Ω I : Type*} [Fintype Ω] [Fintype I] (π : FinDist Ω)
  {S : Submodule ℝ (Ω → ℝ)} {γ : I → ℝ} {x : I → Ω → ℝ} {m : Ω → ℝ}

private theorem zero_optimal (S : Submodule ℝ (Ω → ℝ)) :
    (0 : Ω → ℝ) ∈ TwoFundFrontier.optimal π 0 S 0 := by
  refine (TwoFundFrontier.mem_optimal π 0 S).2 ⟨⟨by simp, by simp⟩, fun z _ ↦ ?_⟩
  simpa only [map_zero] using variance_nonneg π z

/-- The clearing market payoff minimizes variance at its own expected excess payoff. -/
theorem market_optimal (hγ : ∀ i, 0 < γ i)
    (hopt : ∀ i, x i ∈ Choice.maximizers
      (Preference.ofUtility (score π (γ i))) (S : Set (Ω → ℝ)))
    (clear : ∑ i, x i = m) : m ∈ TwoFundFrontier.optimal π 0 S (mean π m) := by
  have hm : m ∈ S := clear ▸ S.sum_mem fun i _ ↦ (hopt i).1
  refine optimal_of_marginal π 2 zero_le_two ⟨by simpa using hm, rfl⟩ ?_
  intro z hz
  have hd : z - m ∈ S := S.sub_mem (by simpa using hz.1) hm
  have hmean : mean π (z - m) = 0 := by rw [map_sub, hz.2, sub_self]
  have hcov : cov π m (z - m) = 0 := by
    simpa only [hmean, mul_zero] using (clearing_price π hγ hopt clear hd).symm
  simp [marginal, hmean, hcov]

/-- A clearing market payoff with positive variance has a positive expected excess payoff. -/
theorem market_mean_pos (hγ : ∀ i, 0 < γ i)
    (hopt : ∀ i, x i ∈ Choice.maximizers
      (Preference.ofUtility (score π (γ i))) (S : Set (Ω → ℝ)))
    (clear : ∑ i, x i = m) (hvar : 0 < cov π m m) : 0 < mean π m := by
  have hm : m ∈ S := clear ▸ S.sum_mem fun i _ ↦ (hopt i).1
  rw [← clearing_price π hγ hopt clear hm] at hvar
  exact pos_of_mul_pos_right hvar (Finset.sum_nonneg fun i _ ↦ (inv_pos.mpr (hγ i)).le)

/-- Scaling the market payoff to the target mean gives a minimum-variance excess payoff. -/
theorem market_fund (hγ : ∀ i, 0 < γ i)
    (hopt : ∀ i, x i ∈ Choice.maximizers
      (Preference.ofUtility (score π (γ i))) (S : Set (Ω → ℝ)))
    (clear : ∑ i, x i = m) (hvar : 0 < cov π m m) (r : ℝ) :
    (r / mean π m) • m ∈ TwoFundFrontier.optimal π 0 S r := by
  have hmean := market_mean_pos π hγ hopt clear hvar
  simpa only [TwoFundFrontier.blend, sub_zero, zero_add] using
    TwoFundFrontier.two_fund (zero_optimal π S) (market_optimal π hγ hopt clear) hmean.ne' r

/-- A competitor at the target mean pays exactly the variance of its residual
relative to the scaled market payoff. -/
theorem variance_gap (hγ : ∀ i, 0 < γ i)
    (hopt : ∀ i, x i ∈ Choice.maximizers
      (Preference.ofUtility (score π (γ i))) (S : Set (Ω → ℝ)))
    (clear : ∑ i, x i = m) (hvar : 0 < cov π m m)
    {r : ℝ} {z : Ω → ℝ} (hz : z ∈ TwoFundFrontier.slice π 0 S r) :
    let w := (r / mean π m) • m
    cov π z z - cov π w w = cov π (z - w) (z - w) := by
  have hmean := market_mean_pos π hγ hopt clear hvar
  simpa only [TwoFundFrontier.blend, sub_zero, zero_add] using
    TwoFundFrontier.variance_gap (zero_optimal π S) (market_optimal π hγ hopt clear) hmean.ne' hz

end MathEconLibExamples.MarketFrontier
