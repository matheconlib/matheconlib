/-
Copyright (c) 2026 jaewoolee013. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jaewoolee013
-/
module

public import MathEconLib.GameTheory.Equilibrium.Problem
public import MathEconLib.Probability.FinDist.ConditionalExpect
public import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Self-fulfilling prices in a pay-as-bid debt auction

A government sells one-period bonds in a sealed-bid auction in which every accepted bid pays its
own price. Debt levels are `0 = debt 0 < ... < debt n`, and rank `k` is the block of bonds between
`debt k` and `debt (k + 1)`.

1. Investors are risk neutral, discount with `δ`, and bid a price for every rank.
2. The government learns its type, sees the bids, and chooses a debt level. It accepts the highest
   bids first. For equal bids, the earlier rank has priority.
3. In period 2 income is drawn, and the government repays or defaults, whichever leaves more
   consumption. At a tie it repays.

Each rank earns zero expected profit before the government type is known. When a rank sells
with positive probability, its price equals the discounted average repayment probability
conditional on sale (`price_eq_conditional`). The set of sellers depends on the bids.
In `pair_two_prices`, two types choose among three debt levels. Both types sell the first eight
bonds in one equilibrium, but only the second type sells them in the other. The first block
therefore costs `3 / 4` per bond in one equilibrium and `1 / 2` in the other.

The theorem `pair_two_receipts` gives both price schedules, choices and receipts together.

## Main definitions

* `Economy`: primitives. Period-2 income has the same law for every type and choice.
* `Economy.problem`: the auction as an `EquilibriumProblem`. A candidate is valid when bids fall
  weakly with rank and break even. A type can change the amount it issues.
* `Economy.IsClean`: strict issuance, no default ties, positive trades and consumption.

## Scope

Pricing is competitive. A government type can change how much it issues at fixed bids.
The model does not allow a lender to change a bid strategically.

If a rank has zero probability of sale, its break-even equation reduces to `0 = 0`. Bid ordering
and optimal issuance can still constrain the quote. When there is at least one rank, `IsClean`
rules out zero-volume equilibria. The two examples do not classify all equilibria.
Randomized issuance is outside the model.

## References

Ricardo Alves Monteiro and Stelios Fourakis (2025), *Discriminatory Price Auctions and
Self-Fulfilling Crises*, version of February 14, 2025.
[Link](https://sfourakis.github.io/Discriminatory_Price_Auctions_and_Self_Fulfilling_Crises.pdf).

The auction protocol and the break-even condition follow this paper. For given government and
lender continuation values, Theorem 1 (Section 4.2) proves uniqueness of the conditional auction
equilibrium under linear utility and the paper's assumptions on choice probabilities. In
particular, the ratio of two choice probabilities must be a strictly increasing function of
the difference in values before taste shocks, with limits `0` and `∞`.

In `pair`, before adding taste, issuing `8` is worth one unit less than issuing `16` at both
price schedules. Yet the probability of issuing `8` divided by that of issuing `16` is `1` at
the high prices and `0` at the low prices. The same value difference gives two different
ratios, so the assumption fails.
-/

@[expose] public section

open MathEconLib.Probability MathEconLib.GameTheory

namespace MathEconLib.Examples.Macroeconomics.DebtAuction

/-- Primitives of the auction. -/
structure Economy (Θ S : Type*) [Fintype Θ] [Fintype S] (n : ℕ) where
  /-- Law of the government's type. -/
  types : FinDist Θ
  /-- Direct utility of a type from ending at a debt level. -/
  taste : Θ → Fin (n + 1) → ℝ
  /-- Debt due in period 2. -/
  debt : Fin (n + 1) → ℝ
  /-- The government may sell nothing. -/
  debt_zero : debt 0 = 0
  /-- Every rank contains a positive number of bonds. -/
  debt_strictMono : StrictMono debt
  /-- Resources of period 1 before the auction. -/
  y1 : ℝ
  /-- Law of the income state of period 2. -/
  states : FinDist S
  /-- Income of period 2. -/
  y2 : S → ℝ
  /-- Consumption of period 2 after default. -/
  out : S → ℝ
  /-- Discount factor of the government. -/
  β : ℝ
  /-- Discount factor of the investors. -/
  δ : ℝ

namespace Economy

variable {Θ S : Type*} [Fintype Θ] [Fintype S] {n : ℕ} (E : Economy Θ S n)
  (p : Fin n → ℝ) (J : Θ → Fin (n + 1))

/-- Repayment is optimal in state `s`. Ties are repaid. -/
def Repays (s : S) (j : Fin (n + 1)) : Prop := E.out s ≤ E.y2 s - E.debt j

/-- Consumption of period 2 under the better decision. -/
def cons2 (s : S) (j : Fin (n + 1)) : ℝ := max (E.y2 s - E.debt j) (E.out s)

open Classical in
/-- Probability that debt level `j` is repaid. -/
noncomputable def repay (j : Fin (n + 1)) : ℝ := E.states.probEvent {s | E.Repays s j}

/-- Number of bonds in rank `k`. -/
def size (k : Fin n) : ℝ := E.debt k.succ - E.debt k.castSucc

/-- Consumption of period 1: every rank below `j` is sold at its own bid. -/
def cons1 (j : Fin (n + 1)) : ℝ := E.y1 + ∑ k, if k.castSucc < j then p k * E.size k else 0

/-- Payoff of type `θ` at debt level `j`, linear in consumption. -/
noncomputable def payoff (θ : Θ) (j : Fin (n + 1)) : ℝ :=
  E.cons1 p j + E.β * E.states.expect (fun s ↦ E.cons2 s j) + E.taste θ j

/-- The types that sell rank `k`. -/
def sellers (k : Fin n) : Set Θ := {θ | k.castSucc < J θ}

omit [Fintype Θ] in
/-- A type sells rank `k` when its debt level lies above the rank. -/
@[simp] lemma mem_sellers {k : Fin n} {θ : Θ} : θ ∈ sellers J k ↔ k.castSucc < J θ := Iff.rfl

instance (k : Fin n) : DecidablePred (· ∈ sellers J k) := fun θ ↦
  inferInstanceAs (Decidable (k.castSucc < J θ))

/-- Rank `k` earns zero expected profit ex ante, before the government type is known.
The lender pays and receives zero when the rank is unsold. At zero sale probability the
equation is `0 = 0`. The conditional price formula requires positive sale probability. -/
def BreaksEven (k : Fin n) : Prop :=
  p k * E.types.probEvent (sellers J k) =
    E.δ * E.types.expect fun θ ↦ if θ ∈ sellers J k then E.repay (J θ) else 0

/-- The auction as an equilibrium problem. States are bids together with a choice for every type. -/
noncomputable def problem :
    EquilibriumProblem Θ ((Fin n → ℝ) × (Θ → Fin (n + 1))) ℝ where
  deviation θ s t := t.1 = s.1 ∧ ∀ θ', θ' ≠ θ → t.2 θ' = s.2 θ'
  value θ s := E.payoff s.1 θ (s.2 θ)
  valid s := Antitone s.1 ∧ ∀ k, E.BreaksEven s.1 s.2 k

/-- An equilibrium is: ordered bids, break-even, and a best debt level for every type. -/
theorem isEquilibrium_iff : E.problem.IsEquilibrium (p, J) ↔
    (Antitone p ∧ ∀ k, E.BreaksEven p J k) ∧ ∀ θ j, E.payoff p θ j ≤ E.payoff p θ (J θ) := by
  classical
  rw [EquilibriumProblem.isEquilibrium_iff]
  refine and_congr_right fun _ ↦ ⟨fun h θ j ↦ ?_, fun h θ t ht ↦ ?_⟩
  · have := h θ (p, Function.update J θ j)
      ⟨rfl, fun θ' hθ' ↦ Function.update_of_ne hθ' _ _⟩
    simpa [problem] using this
  · obtain ⟨p', J'⟩ := t
    obtain ⟨h1, -⟩ : p' = p ∧ _ := ht
    subst h1
    exact h θ (J' θ)

/-- **Adverse selection.** The price of a rank that is sold is the discounted expected repayment
probability conditional on the sale. -/
theorem price_eq_conditional {k : Fin n} (h : E.BreaksEven p J k)
    (hk : 0 < E.types.probEvent (sellers J k)) :
    p k = E.δ * (E.types.conditionalOn (sellers J k) hk).expect fun θ ↦ E.repay (J θ) := by
  rw [BreaksEven, ← E.types.probEvent_smul_expect_conditionalOnOrSelf (sellers J k)
    (fun θ ↦ E.repay (J θ)), ← E.types.conditionalOn_eq_conditionalOnOrSelf _ hk, smul_eq_mul,
    mul_left_comm E.δ, mul_comm (p k)] at h
  exact mul_left_cancel₀ hk.ne' h

/-- If all sellers of a rank end at the same debt level `j`, its price is the price of total debt
`j`: the discounted probability that `j` is repaid. -/
theorem price_eq_of_common_debt {k : Fin n} (h : E.BreaksEven p J k)
    (hk : 0 < E.types.probEvent (sellers J k)) {j : Fin (n + 1)}
    (hj : ∀ θ ∈ sellers J k, J θ = j) : p k = E.δ * E.repay j := by
  rw [E.price_eq_conditional p J h hk, FinDist.expect_conditionalOn_of_forall_mem]
  intro θ hθ
  rw [hj θ hθ]

/-- An equilibrium that hangs on no tie and on no unused quote. -/
structure IsClean : Prop where
  /-- The candidate is an equilibrium. -/
  equilibrium : E.problem.IsEquilibrium (p, J)
  /-- Every type has one best debt level. -/
  strict : ∀ θ j, j ≠ J θ → E.payoff p θ j < E.payoff p θ (J θ)
  /-- Every rank is sold with positive probability. -/
  traded : ∀ k, 0 < E.types.probEvent (sellers J k)
  /-- Default is never a matter of indifference. -/
  no_tie : ∀ s j, E.out s ≠ E.y2 s - E.debt j
  /-- Consumption is positive in period 1 at every debt level. -/
  cons1_pos : ∀ j, 0 < E.cons1 p j
  /-- Consumption is positive in period 2 under both decisions. -/
  cons2_pos : ∀ s j, 0 < E.y2 s - E.debt j ∧ 0 < E.out s

end Economy

open Economy

/-- The fair coin on two points. -/
noncomputable def coin : FinDist (Fin 2) := FinDist.uniform

/-- Each side has probability one half. -/
lemma coin_apply (i : Fin 2) : coin i = 1 / 2 := by
  simp [coin]

/-- Probability of an event under the fair coin. -/
lemma coin_probEvent (e : Set (Fin 2)) [DecidablePred (· ∈ e)] :
    coin.probEvent e = (if 0 ∈ e then 1 / 2 else 0) + if 1 ∈ e then 1 / 2 else 0 := by
  rw [FinDist.probEvent_eq_sum_ite, Fin.sum_univ_two, coin_apply, coin_apply]

/-- Expectation under the fair coin. -/
lemma coin_expect (f : Fin 2 → ℝ) : coin.expect f = 1 / 2 * f 0 + 1 / 2 * f 1 := by
  rw [FinDist.expect_eq_sum, Fin.sum_univ_two]
  simp only [FinDist.pmf_eq_coe, coin_apply, smul_eq_mul]

/-- Two equally likely types. Default costs half of income, which is `24` or `40`. The first type
dislikes debt a little, the second does not. -/
noncomputable def pair : Economy (Fin 2) (Fin 2) 2 where
  types := coin
  taste := ![![0, -1, -4], ![0, 0, 0]]
  debt := ![0, 8, 16]
  debt_zero := rfl
  debt_strictMono := by
    refine Fin.strictMono_iff_lt_succ.2 fun i ↦ ?_
    fin_cases i <;> norm_num
  y1 := 8
  states := coin
  y2 := ![24, 40]
  out := ![12, 20]
  β := 1 / 2
  δ := 1

/-- Debt `8` is always repaid, debt `16` only when income is `40`. -/
lemma pair_repay : pair.repay 0 = 1 ∧ pair.repay 1 = 1 ∧ pair.repay 2 = 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [repay, FinDist.probEvent_eq_sum_ite, Repays, pair, Fin.sum_univ_two, coin_apply]

/-- The law of types, and of income, is the fair coin. -/
@[simp] lemma pair_types : pair.types = coin := rfl

/-- The break-even condition of `pair` in numbers. -/
lemma pair_breaksEven_iff (p : Fin 2 → ℝ) (J : Fin 2 → Fin 3) (k : Fin 2) :
    pair.BreaksEven p J k ↔
      p k * ((if k.castSucc < J 0 then 1 / 2 else 0) + if k.castSucc < J 1 then 1 / 2 else 0) =
        1 / 2 * (if k.castSucc < J 0 then pair.repay (J 0) else 0) +
          1 / 2 * if k.castSucc < J 1 then pair.repay (J 1) else 0 := by
  have hδ : pair.δ = 1 := rfl
  unfold BreaksEven
  rw [pair_types, coin_probEvent, coin_expect, hδ, one_mul]
  simp only [mem_sellers]

/-- Consumption of period 1 at the three debt levels. -/
lemma pair_cons1 (a b : ℝ) : pair.cons1 ![a, b] 0 = 8 ∧ pair.cons1 ![a, b] 1 = 8 + 8 * a ∧
    pair.cons1 ![a, b] 2 = 8 + 8 * a + 8 * b := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [cons1, size, pair, Fin.sum_univ_two] <;> ring

/-- Payoffs: resources `8`, receipts, the discounted value of period 2, taste. -/
lemma pair_payoff (a b : ℝ) (θ : Fin 2) : pair.payoff ![a, b] θ 0 = 24 ∧
    pair.payoff ![a, b] θ 1 = 20 + 8 * a + pair.taste θ 1 ∧
    pair.payoff ![a, b] θ 2 = 17 + 8 * a + 8 * b + pair.taste θ 2 := by
  obtain ⟨h0, h1, h2⟩ := pair_cons1 a b
  simp only [payoff, h0, h1, h2]
  fin_cases θ <;> norm_num [cons2, pair, coin_expect] <;> ring_nf <;> simp

/-- What has to be checked for a clean equilibrium of `pair`. -/
lemma pair_isClean {a b : ℝ} {J : Fin 2 → Fin 3} (hb : 0 < b) (hab : b ≤ a)
    (hs : ∀ θ j, j ≠ J θ → pair.payoff ![a, b] θ j < pair.payoff ![a, b] θ (J θ))
    (ht : ∀ k, 0 < pair.types.probEvent (sellers J k))
    (hz : ∀ k, pair.BreaksEven ![a, b] J k) : pair.IsClean ![a, b] J where
  equilibrium := by
    refine (pair.isEquilibrium_iff _ _).2 ⟨⟨?_, hz⟩, fun θ j ↦ ?_⟩
    · refine Fin.antitone_iff_succ_le.2 fun i ↦ ?_
      fin_cases i
      simpa using hab
    · by_cases h : j = J θ
      · rw [h]
      · exact (hs θ j h).le
  strict := hs
  traded := ht
  no_tie s j := by fin_cases s <;> fin_cases j <;> norm_num [pair]
  cons1_pos j := by
    obtain ⟨h0, h1, h2⟩ := pair_cons1 a b
    fin_cases j
    · exact h0 ▸ by norm_num
    · exact h1 ▸ by linarith
    · exact h2 ▸ by linarith
  cons2_pos s j := by fin_cases s <;> fin_cases j <;> norm_num [pair]

/-- Both types issue, the first `8` and the second `16`. -/
lemma pair_high : pair.IsClean ![3 / 4, 1 / 2] ![1, 2] := by
  obtain ⟨-, r1, r2⟩ := pair_repay
  refine pair_isClean (by norm_num) (by norm_num) (fun θ j hj ↦ ?_) (fun k ↦ ?_) fun k ↦ ?_
  · obtain ⟨h0, h1, h2⟩ := pair_payoff (3 / 4) (1 / 2) θ
    fin_cases θ <;> fin_cases j <;> simp_all <;> norm_num [pair]
  · rw [pair_types, coin_probEvent]
    fin_cases k <;> norm_num
  · rw [pair_breaksEven_iff]
    fin_cases k <;> norm_num [r1, r2]

/-- Only the second type issues. -/
lemma pair_low : pair.IsClean ![1 / 2, 1 / 2] ![0, 2] := by
  obtain ⟨-, r1, r2⟩ := pair_repay
  refine pair_isClean (by norm_num) le_rfl (fun θ j hj ↦ ?_) (fun k ↦ ?_) fun k ↦ ?_
  · obtain ⟨h0, h1, h2⟩ := pair_payoff (1 / 2) (1 / 2) θ
    fin_cases θ <;> fin_cases j <;> simp_all <;> norm_num [pair]
  · rw [pair_types, coin_probEvent]
    fin_cases k <;> norm_num
  · rw [pair_breaksEven_iff]
    fin_cases k <;> norm_num [r1, r2]

/-- **Two self-fulfilling prices.** The economy `pair` has two clean equilibria. In both, debt `16`
is chosen by the second type, and the first eight bonds, sold on the way, cost `3 / 4` in one and
`1 / 2` in the other. -/
theorem pair_two_prices : ∃ (p p' : Fin 2 → ℝ) (J J' : Fin 2 → Fin 3),
    pair.IsClean p J ∧ pair.IsClean p' J' ∧ J 1 = 2 ∧ J' 1 = 2 ∧
      p 0 = 3 / 4 ∧ p' 0 = 1 / 2 :=
  ⟨_, _, _, _, pair_high, pair_low, rfl, rfl, rfl, rfl⟩

/-- **Same debt, different receipts.** The second type sells 16 bonds in both clean equilibria.
It raises 10 when the first type sells eight bonds and 8 when the first type sells none.
Receipts are first-period consumption less initial resources. -/
theorem pair_two_receipts : ∃ (p p' : Fin 2 → ℝ) (J J' : Fin 2 → Fin 3),
    pair.IsClean p J ∧ pair.IsClean p' J' ∧
      J 0 = 1 ∧ J' 0 = 0 ∧ J 1 = 2 ∧ J' 1 = 2 ∧
      pair.debt (J 1) = 16 ∧ pair.debt (J' 1) = 16 ∧
      p 0 = 3 / 4 ∧ p' 0 = 1 / 2 ∧ p 1 = 1 / 2 ∧ p' 1 = 1 / 2 ∧
      pair.cons1 p (J 1) - pair.y1 = 10 ∧ pair.cons1 p' (J' 1) - pair.y1 = 8 := by
  refine ⟨![3 / 4, 1 / 2], ![1 / 2, 1 / 2], ![1, 2], ![0, 2], pair_high, pair_low,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · change pair.cons1 ![3 / 4, 1 / 2] 2 - 8 = 10
    rw [(pair_cons1 _ _).2.2]
    norm_num
  · change pair.cons1 ![1 / 2, 1 / 2] 2 - 8 = 8
    rw [(pair_cons1 _ _).2.2]
    norm_num

end MathEconLib.Examples.Macroeconomics.DebtAuction
