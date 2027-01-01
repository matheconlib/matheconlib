/-
Copyright (c) 2026 jaewoolee013. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jaewoolee013
-/
module

import MathEconLibExamples.Macroeconomics.DebtAuction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Debt auction example: public-import pins and regression checks

The numbers below are written out from the primitives (resources, bids, income, cost of default,
taste), not from the lemmas of the example.
-/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.Examples.Macroeconomics.DebtAuction

/-! ### The main statement -/

example : ∃ (p p' : Fin 2 → ℝ) (J J' : Fin 2 → Fin 3),
    pair.IsClean p J ∧ pair.IsClean p' J' ∧ J 1 = 2 ∧ J' 1 = 2 ∧
      p 0 = 3 / 4 ∧ p' 0 = 1 / 2 :=
  pair_two_prices

example : ∃ (p p' : Fin 2 → ℝ) (J J' : Fin 2 → Fin 3),
    pair.IsClean p J ∧ pair.IsClean p' J' ∧
      J 0 = 1 ∧ J' 0 = 0 ∧ J 1 = 2 ∧ J' 1 = 2 ∧
      pair.debt (J 1) = 16 ∧ pair.debt (J' 1) = 16 ∧
      p 0 = 3 / 4 ∧ p' 0 = 1 / 2 ∧ p 1 = 1 / 2 ∧ p' 1 = 1 / 2 ∧
      pair.cons1 p (J 1) - pair.y1 = 10 ∧ pair.cons1 p' (J' 1) - pair.y1 = 8 :=
  pair_two_receipts

example (p : Fin 2 → ℝ) (J : Fin 2 → Fin 3) :
    pair.IsClean p J ↔
      (p, J) = (![3 / 4, 1 / 2], ![1, 2]) ∨ (p, J) = (![1 / 2, 1 / 2], ![0, 2]) :=
  pair_clean_iff p J

-- A weakening of any field should break this check even when the witnesses still work.
example {Θ S : Type*} [Fintype Θ] [Fintype S] {n : ℕ} (E : Economy Θ S n) (p : Fin n → ℝ)
    (J : Θ → Fin (n + 1)) (h : E.IsClean p J) :
    E.problem.IsEquilibrium (p, J) ∧
      (∀ θ j, j ≠ J θ → E.payoff p θ j < E.payoff p θ (J θ)) ∧
      (∀ k, 0 < E.types.probEvent (Economy.sellers J k)) ∧
      (∀ s j, E.out s ≠ E.y2 s - E.debt j) ∧
      (∀ j, 0 < E.cons1 p j) ∧ ∀ s j, 0 < E.y2 s - E.debt j ∧ 0 < E.out s :=
  ⟨h.equilibrium, h.strict, h.traded, h.no_tie, h.cons1_pos, h.cons2_pos⟩

-- The low-price bids are equal, but the issuance choices are strict.
example : pair.payoff ![1 / 2, 1 / 2] 1 1 = 24 ∧
    pair.payoff ![1 / 2, 1 / 2] 1 2 = 25 := by
  obtain ⟨_, h1, h2⟩ := pair_payoff (1 / 2) (1 / 2) 1
  rw [h1, h2]
  norm_num [pair]

/-! ### Payoffs from primitive utility

`resources + receipts + β * (average of the better of repaying and defaulting) + taste` -/

example : pair.payoff ![3 / 4, 1 / 2] 0 0 =
    8 + 1 / 2 * (1 / 2 * max (24 - 0) (24 / 2) + 1 / 2 * max (40 - 0) (40 / 2)) + 0 := by
  rw [(pair_payoff _ _ _).1]; norm_num

example : pair.payoff ![3 / 4, 1 / 2] 0 1 = (8 + 8 * (3 / 4)) +
    1 / 2 * (1 / 2 * max (24 - 8) (24 / 2) + 1 / 2 * max (40 - 8) (40 / 2)) + -1 := by
  rw [(pair_payoff _ _ _).2.1]; norm_num [pair]

example : pair.payoff ![3 / 4, 1 / 2] 0 2 = (8 + 8 * (3 / 4) + 8 * (1 / 2)) +
    1 / 2 * (1 / 2 * max (24 - 16) (24 / 2) + 1 / 2 * max (40 - 16) (40 / 2)) + -4 := by
  rw [(pair_payoff _ _ _).2.2]; norm_num [pair]

example : pair.payoff ![1 / 2, 1 / 2] 1 2 = (8 + 8 * (1 / 2) + 8 * (1 / 2)) +
    1 / 2 * (1 / 2 * max (24 - 16) (24 / 2) + 1 / 2 * max (40 - 16) (40 / 2)) + 0 := by
  rw [(pair_payoff _ _ _).2.2]; norm_num [pair]

/-! ### Fair prices: each choice profile allows one price for each rank that it trades -/

example (a b : ℝ) : pair.BreaksEven ![a, b] ![1, 2] 0 ↔ a = (1 / 2 * 1 + 1 / 2 * (1 / 2)) / 1 := by
  obtain ⟨-, r1, r2⟩ := pair_repay
  rw [pair_breaksEven_iff]
  norm_num [r1, r2]

example (a b : ℝ) : pair.BreaksEven ![a, b] ![1, 2] 1 ↔ b = 1 / 2 := by
  obtain ⟨-, r1, r2⟩ := pair_repay
  rw [pair_breaksEven_iff]
  norm_num [r1, r2]
  constructor <;> intro h <;> linarith

example (a b : ℝ) : pair.BreaksEven ![a, b] ![0, 2] 0 ↔ a = 1 / 2 := by
  obtain ⟨r0, -, r2⟩ := pair_repay
  rw [pair_breaksEven_iff]
  norm_num [r0, r2]
  constructor <;> intro h <;> linarith

/-- Prices and choices of the two equilibria cannot be exchanged. -/
example : ¬ pair.problem.IsEquilibrium (![1 / 2, 1 / 2], ![1, 2]) ∧
    ¬ pair.problem.IsEquilibrium (![3 / 4, 1 / 2], ![0, 2]) := by
  obtain ⟨r0, r1, r2⟩ := pair_repay
  constructor <;> intro h <;>
    · have := ((pair.isEquilibrium_iff _ _).1 h).1.2 0
      rw [pair_breaksEven_iff] at this
      norm_num [r0, r1, r2] at this

/-! ### Bids that rise with the rank -/

/-- The best bids are accepted first. With the bids `0` for the first and `3 / 4` for the second
rank, selling nothing would pass every other condition: both ranks are unsold, and no type gains
from selling the ranks in order. It is not an equilibrium, because the second type gains from
selling eight bonds at `3 / 4`. -/
example : (∀ k, pair.BreaksEven ![0, 3 / 4] ![0, 0] k) ∧
    (∀ θ j, pair.payoff ![0, 3 / 4] θ j ≤ pair.payoff ![0, 3 / 4] θ (![0, 0] θ)) ∧
    ¬ pair.problem.IsEquilibrium (![0, 3 / 4], ![0, 0]) ∧
    pair.payoff ![3 / 4, 0] 1 0 < pair.payoff ![3 / 4, 0] 1 1 := by
  refine ⟨fun k ↦ ?_, fun θ j ↦ ?_, fun h ↦ ?_, ?_⟩
  · rw [pair_breaksEven_iff]
    fin_cases k <;> norm_num
  · obtain ⟨e0, e1, e2⟩ := pair_payoff 0 (3 / 4) θ
    fin_cases θ <;> fin_cases j <;> simp_all <;> norm_num [pair]
  · have := ((pair.isEquilibrium_iff _ _).1 h).1.1 (show (0 : Fin 2) ≤ 1 by decide)
    norm_num at this
  · obtain ⟨e0, e1, -⟩ := pair_payoff (3 / 4) 0 1
    rw [e0, e1]
    norm_num [pair]

/-! ### Ranks that are never sold -/

/-- If both types stop at `8`, every quote of at most `3 / 8` for the unsold rank gives an
equilibrium. These equilibria differ in an unused quote only, and `IsClean` excludes them. -/
example {c : ℝ} (hc : c ≤ 3 / 8) :
    pair.problem.IsEquilibrium (![1, c], ![1, 1]) ∧ ¬ pair.IsClean ![1, c] ![1, 1] := by
  obtain ⟨-, r1, -⟩ := pair_repay
  refine ⟨(pair.isEquilibrium_iff _ _).2 ⟨⟨?_, fun k ↦ ?_⟩, fun θ j ↦ ?_⟩, fun h ↦ ?_⟩
  · refine Fin.antitone_iff_succ_le.2 fun i ↦ ?_
    fin_cases i
    simpa using hc.trans (by norm_num)
  · rw [pair_breaksEven_iff]
    fin_cases k <;> norm_num [r1]
  · obtain ⟨e0, e1, e2⟩ := pair_payoff 1 c θ
    fin_cases θ <;> fin_cases j <;> simp_all <;> norm_num [pair] <;> linarith
  · have := h.traded 1
    rw [pair_types, coin_probEvent] at this
    norm_num at this

-- Zero bids and zero issuance satisfy the weak conditions but do not give traded prices.
example : pair.problem.IsEquilibrium (![0, 0], ![0, 0]) ∧ ¬ pair.IsClean ![0, 0] ![0, 0] := by
  refine ⟨(pair.isEquilibrium_iff _ _).2 ⟨⟨?_, fun k ↦ ?_⟩, fun θ j ↦ ?_⟩, fun h ↦ ?_⟩
  · refine Fin.antitone_iff_succ_le.2 fun i ↦ ?_
    fin_cases i
    norm_num
  · rw [pair_breaksEven_iff]
    fin_cases k <;> norm_num
  · obtain ⟨e0, e1, e2⟩ := pair_payoff 0 0 θ
    fin_cases θ <;> fin_cases j <;> simp_all <;> norm_num [pair]
  · have := h.traded 0
    rw [pair_types, coin_probEvent] at this
    norm_num at this

/-! ### Indifference -/

/-- At a tie the government repays: with debt equal to the cost of default repayment is optimal. -/
example {Θ S : Type*} [Fintype Θ] [Fintype S] {n : ℕ} (E : Economy Θ S n) (s : S) (j : Fin (n + 1))
    (h : E.debt j = E.y2 s - E.out s) : E.Repays s j := by
  unfold Economy.Repays
  rw [h, sub_sub_cancel]

/-- The first type is indifferent between selling nothing and selling eight bonds exactly at the
price `5 / 8`, strictly between the two equilibrium prices. -/
example (a b : ℝ) : pair.payoff ![a, b] 0 0 = pair.payoff ![a, b] 0 1 ↔ a = 5 / 8 := by
  obtain ⟨e0, e1, -⟩ := pair_payoff a b 0
  rw [e0, e1]
  norm_num [pair]
  constructor <;> intro h <;> linarith
