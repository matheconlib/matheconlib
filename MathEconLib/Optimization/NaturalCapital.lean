/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Investment in natural capital over a finite succession of generations

At stock s, a generation receives services a s, invests x at cost c x, and passes on
r s + x. The discount factor is b and the terminal generation values inherited stock
at h per unit. The economic interpretation uses nonnegative stock and coefficients,
with retention and discount factors at most one. Only nonnegative discounting and
a nonnegative investment cap K are needed for the optimization proof.

A schedule u is indexed by the number of generations remaining *after* the action.
The last decision therefore uses u 0. Unused entries can be set to zero. Linearity
and the stock-independent cap make the optimal schedule independent of initial stock.
-/

@[expose] public section

namespace MathEconLib.Optimization.NaturalCapital

noncomputable section

/-- Present value of a fixed investment schedule, including the terminal inheritance. -/
def payoff (a c r b h : ℝ) (u : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0, s => h * s
  | n + 1, s => a * s - c * u n + b * payoff a c r b h u n (r * s + u n)

/-- Marginal service and inheritance value of one additional unit of initial stock. -/
def price (a r b h : ℝ) : ℕ → ℝ
  | 0 => h
  | n + 1 => a + b * price a r b h n * r

/-- Invest at capacity when discounted continuation value covers cost, including ties. -/
def invest (a c r b h K : ℝ) (n : ℕ) : ℝ :=
  if c ≤ b * price a r b h n then K else 0

variable {a c r b h K : ℝ}

/-- For any fixed schedule, initial stock changes value by exactly its shadow price
times the change in stock. -/
theorem stock_difference (a c r b h : ℝ) (u : ℕ → ℝ) (n : ℕ) (s t : ℝ) :
    payoff a c r b h u n s - payoff a c r b h u n t = price a r b h n * (s - t) := by
  induction n generalizing s t with
  | zero => simp only [payoff, price]; ring
  | succ n ih =>
    simp only [payoff, price]
    linear_combination b * ih (r * s + u n) (r * t + u n)

/-- The threshold policy satisfies the cap at all horizons. -/
theorem invest_bounds (hK : 0 ≤ K) (a c r b h : ℝ) (n : ℕ) :
    0 ≤ invest a c r b h K n ∧ invest a c r b h K n ≤ K := by
  unfold invest
  split
  · exact ⟨hK, le_rfl⟩
  · exact ⟨le_rfl, hK⟩

/-- A feasible alternative cannot improve the net continuation contribution. -/
theorem marginal_optimal {x : ℝ} (hx : 0 ≤ x) (hcap : x ≤ K) (a c r b h : ℝ) (n : ℕ) :
    (b * price a r b h n - c) * x ≤
      (b * price a r b h n - c) * invest a c r b h K n := by
  unfold invest
  split
  next he => exact mul_le_mul_of_nonneg_left hcap (sub_nonneg.mpr he)
  next he => exact mul_le_mul_of_nonpos_left hx (sub_nonpos.mpr (le_of_not_ge he))

/-- Backward induction compares the proposed plan with every feasible schedule.
It first improves the future schedule at the alternative's inherited stock. -/
theorem payoff_le (hb : 0 ≤ b) {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n ∧ u n ≤ K)
    (a c r h : ℝ) (n : ℕ) (s : ℝ) :
    payoff a c r b h u n s ≤ payoff a c r b h (invest a c r b h K) n s := by
  induction n generalizing s with
  | zero => simp only [payoff, le_refl]
  | succ n ih =>
    let v := invest a c r b h K
    have hf := mul_le_mul_of_nonneg_left (ih (r * s + u n)) hb
    have hs := stock_difference a c r b h v n (r * s + u n) (r * s + v n)
    have hm := marginal_optimal (hu n).1 (hu n).2 a c r b h n
    simp only [payoff]
    unfold v at hs
    have he := congrArg (fun z : ℝ ↦ b * z) hs
    dsimp only at he
    linarith only [hf, he, hm]

/-- The optimal value is affine in inherited stock. The threshold schedule attains it. -/
theorem greatest_payoff (hb : 0 ≤ b) (hK : 0 ≤ K) (a c r h : ℝ) (n : ℕ) (s : ℝ) :
    IsGreatest ((fun u ↦ payoff a c r b h u n s) ''
      {u : ℕ → ℝ | ∀ i, 0 ≤ u i ∧ u i ≤ K})
      (payoff a c r b h (invest a c r b h K) n 0 + price a r b h n * s) := by
  have hs := stock_difference a c r b h (invest a c r b h K) n s 0
  rw [sub_zero, sub_eq_iff_eq_add'] at hs
  rw [← hs]
  refine ⟨⟨invest a c r b h K, invest_bounds hK a c r b h, rfl⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact payoff_le hb hu a c r h n s

end

end MathEconLib.Optimization.NaturalCapital
