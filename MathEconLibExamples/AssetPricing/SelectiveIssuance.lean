/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathEconLib.Probability.FinDist.Chebyshev
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Break-even issuance prices with selective allocations

A risk-neutral investor pays the issue price per unit allocated. With positive
expected allocation, break-even pricing equates the quote to expected allocated
payoff divided by expected allocation. If allocations decrease with payoff on
the support, the quote is at most the prior mean payoff. Strict variation at two
positive-mass outcomes gives a strict discount.

The allocation rule is supplied. This example covers the pricing implication
of selective allocations. It leaves subscription decisions and equilibrium
allocation to a separate model.

## Reference

Kevin Rock (1986), *Why New Issues Are Underpriced*, Journal of Financial Economics
15 (1–2), 187–212. [DOI: 10.1016/0304-405X(86)90054-1](https://www.sciencedirect.com/science/article/pii/0304405X86900541).
-/

@[expose] public noncomputable section

open MathEconLib.Probability

namespace MathEconLib.Examples.AssetPricing.SelectiveIssuance

variable {Ω : Type*} [Fintype Ω] (p : FinDist Ω) (allocation payoff : Ω → ℝ)

/-- With positive expected allocation, the unique break-even quote is the mean
payoff weighted by allocation. -/
theorem breakEven_iff (ha : 0 < p.expect allocation) (quote : ℝ) :
    p.expect (fun ω ↦ allocation ω * (payoff ω - quote)) = 0 ↔
      quote = p.expect (allocation * payoff) / p.expect allocation := by
  have h : (fun ω ↦ allocation ω * (payoff ω - quote)) =
      (fun ω ↦ (allocation * payoff) ω - (quote • allocation) ω) := by
    funext ω
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h, p.expect_sub, p.expect_smul, smul_eq_mul, eq_div_iff ha.ne']
  exact ⟨fun hzero ↦ (sub_eq_zero.mp hzero).symm, fun heq ↦ sub_eq_zero.mpr heq.symm⟩

/-- Decreasing allocations in payoff give a break-even quote at most the prior mean. -/
theorem breakEven_le_expect (ha : 0 < p.expect allocation)
    (horder : AntivaryOn allocation payoff (p.support : Set Ω)) {quote : ℝ}
    (hq : p.expect (fun ω ↦ allocation ω * (payoff ω - quote)) = 0) :
    quote ≤ p.expect payoff := by
  rw [(breakEven_iff p allocation payoff ha quote).mp hq, div_le_iff₀ ha,
    mul_comm (p.expect payoff) (p.expect allocation)]
  exact p.expect_mul_le_mul_expect_of_antivaryOn horder

/-- Strictly smaller allocation at a strictly larger payoff on the support yields
a strict discount at the break-even quote. -/
theorem breakEven_lt_expect (ha : 0 < p.expect allocation)
    (horder : AntivaryOn allocation payoff (p.support : Set Ω)) {i j : Ω}
    (hi : i ∈ p.support) (hj : j ∈ p.support) (halloc : allocation j < allocation i)
    (hpay : payoff i < payoff j) {quote : ℝ}
    (hq : p.expect (fun ω ↦ allocation ω * (payoff ω - quote)) = 0) :
    quote < p.expect payoff := by
  rw [(breakEven_iff p allocation payoff ha quote).mp hq, div_lt_iff₀ ha,
    mul_comm (p.expect payoff) (p.expect allocation)]
  exact p.expect_mul_lt_mul_expect_of_antivaryOn horder hi hj halloc hpay

/-- The prior gives equal mass to the low and high payoffs. -/
def prior : FinDist Bool := FinDist.uniform

/-- The security pays zero in the low state and two in the high state. -/
def twoStatePayoff (high : Bool) : ℝ := if high then 2 else 0

/-- The investor gets one unit in the low state and half a unit in the high state. -/
def twoStateAllocation (high : Bool) : ℝ := if high then 1 / 2 else 1

private theorem expect_allocation : prior.expect twoStateAllocation = 3 / 4 := by
  norm_num [prior, FinDist.expect_eq_sum, FinDist.uniform_pmf, Fintype.sum_bool, twoStateAllocation,
    smul_eq_mul]

private theorem expect_allocated_payoff :
    prior.expect (twoStateAllocation * twoStatePayoff) = 1 / 2 := by
  norm_num [prior, FinDist.expect_eq_sum, FinDist.uniform_pmf, Fintype.sum_bool, twoStateAllocation,
    twoStatePayoff, Pi.mul_apply, smul_eq_mul]

/-- The prior mean payoff is one. -/
theorem expect_payoff : prior.expect twoStatePayoff = 1 := by
  norm_num [prior, FinDist.expect_eq_sum, FinDist.uniform_pmf, Fintype.sum_bool, twoStatePayoff,
    smul_eq_mul]

/-- The unique break-even quote for the selective allocation rule is two thirds. -/
theorem twoState_breakEven_iff (quote : ℝ) :
    prior.expect (fun ω ↦ twoStateAllocation ω * (twoStatePayoff ω - quote)) = 0 ↔
      quote = 2 / 3 := by
  have hp : 0 < prior.expect twoStateAllocation := by rw [expect_allocation]; norm_num
  rw [breakEven_iff prior twoStateAllocation twoStatePayoff hp,
    expect_allocated_payoff, expect_allocation]
  norm_num

/-- The selective allocation example instantiates the strict discount theorem. -/
theorem twoState_breakEven_below_mean : (2 / 3 : ℝ) < prior.expect twoStatePayoff := by
  apply breakEven_lt_expect prior twoStateAllocation twoStatePayoff (i := false) (j := true)
  · rw [expect_allocation]
    norm_num
  · intro i _ j _ h
    cases i <;> cases j <;> norm_num [twoStatePayoff] at h
    norm_num [twoStateAllocation]
  · norm_num [prior, FinDist.support, FinDist.uniform_pmf]
  · norm_num [prior, FinDist.support, FinDist.uniform_pmf]
  · norm_num [twoStateAllocation]
  · norm_num [twoStatePayoff]
  · exact (twoState_breakEven_iff _).mpr rfl

/-- With only the high state in the prior's support, the break-even quote equals
the prior mean, even though the allocation rule differs across the two states. -/
theorem highStateOnly_breakEven_iff (quote : ℝ) :
    (FinDist.pure true).expect (fun ω ↦ twoStateAllocation ω *
      (twoStatePayoff ω - quote)) = 0 ↔ quote = 2 := by
  rw [FinDist.expect_pure]
  change (1 / 2 : ℝ) * (2 - quote) = 0 ↔ quote = 2
  have h : (1 / 2 : ℝ) ≠ 0 := by norm_num
  rw [mul_eq_zero, or_iff_right h, sub_eq_zero]
  exact eq_comm

end MathEconLib.Examples.AssetPricing.SelectiveIssuance
