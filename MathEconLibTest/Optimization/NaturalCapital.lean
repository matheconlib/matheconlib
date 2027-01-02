/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib

/-!
# NaturalCapital public API and application
-/

public section

open MathEconLib.Optimization.NaturalCapital

namespace MathEconLibTest.Optimization.NaturalCapital

/-- With no terminal salvage, only the earlier generation invests. -/
theorem two_generations :
    invest 4 1 1 (1 / 2) 0 3 1 = 3 ∧ invest 4 1 1 (1 / 2) 0 3 0 = 0 := by
  norm_num [invest, price]

example : IsGreatest ((fun u ↦ payoff 4 1 1 (1 / 2) 0 u 2 0) ''
    {u : ℕ → ℝ | ∀ i, 0 ≤ u i ∧ u i ≤ 3}) 3 := by
  have h := greatest_payoff (b := 1 / 2) (K := 3) (by norm_num) (by norm_num) 4 1 1 0 2 0
  rw [show payoff 4 1 1 (1 / 2) 0 (invest 4 1 1 (1 / 2) 0 3) 2 0 +
    price 4 1 (1 / 2) 0 2 * 0 = 3 by norm_num [payoff, invest, price]] at h
  exact h

example (a c r b h : ℝ) (u : ℕ → ℝ) (n : ℕ) (s t : ℝ) :
    payoff a c r b h u n s - payoff a c r b h u n t = price a r b h n * (s - t) :=
  stock_difference a c r b h u n s t

end MathEconLibTest.Optimization.NaturalCapital
