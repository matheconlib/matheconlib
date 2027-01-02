/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLibExamples

/-! Sharp state-price sign controls for a two-state market payoff. -/

set_option linter.privateModule false

noncomputable section

open MathEconLib.Probability MathEconLibExamples.PortfolioAllocation

private def law : FinDist Bool := FinDist.uniform
private def market (w : Bool) : ℝ := if w then 4 else 0
private def highClaim (w : Bool) : ℝ := if w = true then 1 else 0

private theorem market_mean : mean law market = 2 := by
  change law.expect market = 2
  norm_num [law, market, FinDist.expect_eq_sum, FinDist.uniform_pmf, Fintype.sum_bool,
    smul_eq_mul]

/-- Positive risk tolerance by itself does not ensure nonnegative prices. -/
example : equilibriumPrice law 1 market highClaim = -1 / 2 := by
  rw [show highClaim = fun w => if w = true then (1 : ℝ) else 0 from rfl,
    equilibriumPrice_singleton, affineDensity, market_mean]
  norm_num [law, market, FinDist.uniform_pmf]

/-- The price is zero exactly at the pointwise sign threshold in this example. -/
example : equilibriumPrice law 2 market highClaim = 0 := by
  rw [show highClaim = fun w => if w = true then (1 : ℝ) else 0 from rfl,
    equilibriumPrice_singleton, affineDensity, market_mean]
  norm_num [law, market, FinDist.uniform_pmf]

/-- Larger risk tolerance makes the same state claim strictly positive. -/
example : equilibriumPrice law 4 market highClaim = 1 / 4 := by
  rw [show highClaim = fun w => if w = true then (1 : ℝ) else 0 from rfl,
    equilibriumPrice_singleton, affineDensity, market_mean]
  norm_num [law, market, FinDist.uniform_pmf]

example : equilibriumPrice law 1 market (fun _ => 1) = 1 :=
  equilibriumPrice_const law 1 market 1
