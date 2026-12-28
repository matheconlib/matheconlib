/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Durable protection and emergency reserves under repeated disasters

After observing the current hazard, a planner can release inventory and spend a
common budget on durable construction and replenishment. Existing capital reduces
damage each period. Only unused inventory survives. Purchases arrive next period
after deterioration. A monetary unit buys one unit of either stock.

Payoffs are avoided damage relative to an unprotected baseline, less expenditure.
The linear specification assumes constant marginal benefits over the relevant
stock range, no storage ceiling and an exogenous finite Markov hazard process.
It does not impose a saturation point at which all damage has been prevented.

Following the finite backward induction of Bellman (1957), *Dynamic Programming*,
`isGreatest_returns` proves an affine optimum over contingent plans. `score_gap`
prices a first decision followed by optimal continuation. `score_eq_iff` includes
ties, idle budgets, and partial release.
-/

@[expose] public section

namespace MathEconLib.Welfare.ClimateCapital

open MathEconLib.Probability

/-- Hazard process, marginal avoided losses and period resources. -/
structure Environment (S : Type*) [Fintype S] where
  /-- Conditional distribution of the next report. -/
  next : S → FinDist S
  /-- Discount factor for future net benefits. -/
  discount : ℝ
  discount_nonneg : 0 ≤ discount
  /-- Current avoided loss per unit of installed capital. -/
  protection : S → ℝ
  /-- Current avoided loss per unit released. -/
  relief : S → ℝ
  /-- Surviving fraction of installed capital. -/
  durable : S → ℝ
  durable_mem : ∀ s, durable s ∈ Set.Icc 0 1
  /-- Surviving fraction of unused reserves. -/
  retention : S → ℝ
  retention_mem : ∀ s, retention s ∈ Set.Icc 0 1
  /-- Available spending before allocating between the two stocks. -/
  budget : S → ℝ
  budget_nonneg : ∀ s, 0 ≤ budget s

/-- Release is out of opening inventory. Both purchases have a one-period lead time. -/
structure Action where
  /-- Emergency inventory used today. -/
  release : ℝ
  /-- New durable investment. -/
  build : ℝ
  /-- New inventory ordered. -/
  refill : ℝ

/-- Physical and financial constraints given opening inventory R and budget B. -/
def Feasible (R B : ℝ) (a : Action) : Prop :=
  0 ≤ a.release ∧ a.release ≤ R ∧ 0 ≤ a.build ∧ 0 ≤ a.refill ∧ a.build + a.refill ≤ B

/-- Coefficients of the continuation value. -/
structure Prices where
  /-- Value starting with neither stock. -/
  base : ℝ
  /-- Marginal value of installed protection. -/
  capital : ℝ
  /-- Marginal value of available inventory. -/
  reserve : ℝ

/-- Value at installed capital K and opening emergency reserve R. -/
noncomputable def worth (v : Prices) (K R : ℝ) : ℝ :=
  v.base + K * v.capital + R * v.reserve

/-- Net return to an extra unit of this period's budget, at discounted next
stock prices p and q. The outside option is to leave funds unused. -/
noncomputable def rent (p q : ℝ) : ℝ := max 0 (max (p - 1) (q - 1))

variable {S : Type*} [Fintype S] (m : Environment S)

/-- Discounted expected next value of a unit in the specified account. -/
noncomputable def future (s : S) (v : S → Prices) (f : Prices → ℝ) : ℝ :=
  m.discount * (m.next s).expect (fun t => f (v t))

/-- Zero salvage at horizon zero. At a positive horizon, one reserve unit can
either prevent damage now or survive into the next period. -/
noncomputable def prices : ℕ → S → Prices
  | 0, _ => ⟨0, 0, 0⟩
  | n + 1, s =>
    let p := future m s (prices n) Prices.capital
    let q := future m s (prices n) Prices.reserve
    ⟨future m s (prices n) Prices.base + m.budget s * rent p q,
      m.protection s + m.durable s * p, max (m.relief s) (m.retention s * q)⟩

variable (s : S) (K R : ℝ)

/-- Current net benefit and discounted continuation, with the next decision
allowed to depend on the next report. -/
noncomputable def payoff (a : Action) (w : S → ℝ) : ℝ :=
  K * m.protection s + a.release * m.relief s - a.build - a.refill +
    m.discount * (m.next s).expect w

/-- All attainable expected returns. The current action is common to all next
reports. Each branch can then choose its own feasible continuation. -/
def returns : ℕ → S → ℝ → ℝ → Set ℝ
  | 0, _, _, _ => {0}
  | n + 1, t, k, r => {z | ∃ a, Feasible r (m.budget t) a ∧ ∃ w : S → ℝ,
      (∀ u, w u ∈ returns n u (m.durable t * k + a.build)
        (m.retention t * (r - a.release) + a.refill)) ∧ z = payoff m t k a w}

/-- Return from one action with the affine continuation for n remaining periods. -/
noncomputable def score (n : ℕ) (a : Action) : ℝ :=
  payoff m s K a fun t => worth (prices m n t) (m.durable s * K + a.build)
    (m.retention s * (R - a.release) + a.refill)

private theorem expect_worth (d : FinDist S) (v : S → Prices) (x y : ℝ) :
    d.expect (fun t => worth (v t) x y) =
      d.expect (fun t => (v t).base) + x * d.expect (fun t => (v t).capital) +
        y * d.expect (fun t => (v t).reserve) := by
  simp only [worth, FinDist.expect_eq_sum, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  simp only [mul_left_comm _ x, mul_left_comm _ y]

/-- Exact loss from a proposed action. The first two terms price inventory
used or carried at a disadvantage. The others price idle funds and both uses
of the budget. All five terms are nonnegative for feasible actions. -/
theorem score_gap (n : ℕ) (a : Action) :
    let p := future m s (prices m n) Prices.capital
    let q := future m s (prices m n) Prices.reserve
    let h := max (m.relief s) (m.retention s * q)
    let l := rent p q
    worth (prices m (n + 1) s) K R - score m s K R n a =
      (h - m.relief s) * a.release + (h - m.retention s * q) * (R - a.release) +
      l * (m.budget s - (a.build + a.refill)) +
      (l - (p - 1)) * a.build + (l - (q - 1)) * a.refill := by
  rw [score, payoff, expect_worth, prices]
  simp only [worth, future]
  ring

/-- Release and carry must each earn the higher of immediate relief e and
carry value c whenever used. Positive purchases must earn the budget rent,
and slack is allowed only at zero rent. -/
def MeetsPrices (R B e c p q : ℝ) (a : Action) : Prop :=
  (max e c = e ∨ a.release = 0) ∧
  (max e c = c ∨ R = a.release) ∧
  (rent p q = 0 ∨ B = a.build + a.refill) ∧
  (rent p q = p - 1 ∨ a.build = 0) ∧
  (rent p q = q - 1 ∨ a.refill = 0)

private theorem score_certificate (n : ℕ) {a : Action} (ha : Feasible R (m.budget s) a) :
    let p := future m s (prices m n) Prices.capital
    let q := future m s (prices m n) Prices.reserve
    score m s K R n a ≤ worth (prices m (n + 1) s) K R ∧
    (score m s K R n a = worth (prices m (n + 1) s) K R ↔
      MeetsPrices R (m.budget s) (m.relief s) (m.retention s * q) p q a) := by
  intro p q
  obtain ⟨hu, hur, hx, hy, hb⟩ := ha
  have h₁ := mul_nonneg (sub_nonneg.mpr
    (le_max_left (m.relief s) (m.retention s * q))) hu
  have h₂ := mul_nonneg (sub_nonneg.mpr
    (le_max_right (m.relief s) (m.retention s * q))) (sub_nonneg.mpr hur)
  have h₃ := mul_nonneg (show 0 ≤ rent p q from le_max_left _ _) (sub_nonneg.mpr hb)
  have h₄ := mul_nonneg (sub_nonneg.mpr (show p - 1 ≤ rent p q from
    (le_max_left _ _).trans (le_max_right _ _))) hx
  have h₅ := mul_nonneg (sub_nonneg.mpr (show q - 1 ≤ rent p q from
    (le_max_right _ _).trans (le_max_right _ _))) hy
  have h₁₂ := add_nonneg h₁ h₂
  have h₁₂₃ := add_nonneg h₁₂ h₃
  have h₁₂₃₄ := add_nonneg h₁₂₃ h₄
  constructor
  · rw [← sub_nonneg, score_gap]
    exact add_nonneg h₁₂₃₄ h₅
  · rw [eq_comm, ← sub_eq_zero, score_gap, add_eq_zero_iff_of_nonneg h₁₂₃₄ h₅,
      add_eq_zero_iff_of_nonneg h₁₂₃ h₄, add_eq_zero_iff_of_nonneg h₁₂ h₃,
      add_eq_zero_iff_of_nonneg h₁ h₂]
    simp only [MeetsPrices, mul_eq_zero, sub_eq_zero, and_assoc]

/-- A feasible first action followed by optimal continuation attains the
full value exactly when it meets the dispatch and investment price tests. -/
theorem score_eq_iff (n : ℕ) {a : Action} (ha : Feasible R (m.budget s) a) :
    let p := future m s (prices m n) Prices.capital
    let q := future m s (prices m n) Prices.reserve
    score m s K R n a = worth (prices m (n + 1) s) K R ↔
      MeetsPrices R (m.budget s) (m.relief s) (m.retention s * q) p q a :=
  (score_certificate m s K R n ha).2

private theorem exists_action {B : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) (e c p q : ℝ) :
    ∃ a, Feasible R B a ∧ MeetsPrices R B e c p q a := by
  have release : ∃ u : ℝ, 0 ≤ u ∧ u ≤ R ∧ (max e c = e ∨ u = 0) ∧ (max e c = c ∨ R = u) := by
    rcases max_choice e c with h | h
    · exact ⟨R, hR, le_rfl, .inl h, .inr rfl⟩
    · exact ⟨0, le_rfl, hR, .inr rfl, .inl h⟩
  obtain ⟨u, hu, hur, he, hc⟩ := release
  rcases max_choice 0 (max (p - 1) (q - 1)) with hz | hz
  · exact ⟨⟨u, 0, 0⟩, ⟨hu, hur, le_rfl, le_rfl, by simpa⟩,
      he, hc, .inl hz, .inr rfl, .inr rfl⟩
  rcases max_choice (p - 1) (q - 1) with hp | hq
  · exact ⟨⟨u, B, 0⟩, ⟨hu, hur, hB, le_rfl, by simp⟩,
      he, hc, .inr (add_zero B).symm, .inl (hz.trans hp), .inr rfl⟩
  · exact ⟨⟨u, 0, B⟩, ⟨hu, hur, le_rfl, hB, by simp⟩,
      he, hc, .inr (zero_add B).symm, .inr rfl, .inl (hz.trans hq)⟩

/-- For any finite horizon and nonnegative opening stocks, the affine value
is attained and dominates all feasible, history-dependent contingent plans. -/
theorem isGreatest_returns (n : ℕ) (hK : 0 ≤ K) (hR : 0 ≤ R) :
    IsGreatest (returns m n s K R) (worth (prices m n s) K R) := by
  induction n generalizing s K R with
  | zero => simp [returns, prices, worth, IsGreatest]
  | succ n ih =>
    have step (a : Action) (ha : Feasible R (m.budget s) a) (u : S) :=
      ih u (m.durable s * K + a.build) (m.retention s * (R - a.release) + a.refill)
        (add_nonneg (mul_nonneg (m.durable_mem s).1 hK) ha.2.2.1)
        (add_nonneg (mul_nonneg (m.retention_mem s).1 (sub_nonneg.mpr ha.2.1)) ha.2.2.2.1)
    rw [returns]
    constructor
    · obtain ⟨a, ha, hm⟩ := exists_action R hR (m.budget_nonneg s) (m.relief s)
        (m.retention s * future m s (prices m n) Prices.reserve)
        (future m s (prices m n) Prices.capital) (future m s (prices m n) Prices.reserve)
      exact ⟨a, ha, _, fun u => (step a ha u).1, ((score_eq_iff m s K R n ha).mpr hm).symm⟩
    · rintro z ⟨a, ha, w, hw, rfl⟩
      refine le_trans ?_ (score_certificate m s K R n ha).1
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        ((m.next s).expect_mono _ _ fun u => (step a ha u).2 (hw u)) m.discount_nonneg)

/-- A change of budget schedule leaves the physical hazard process intact. -/
def withBudget (b : S → ℝ) (hb : ∀ t, 0 ≤ b t) : Environment S :=
  { m with budget := b, budget_nonneg := hb }

/-- Expected discounted sum of each period's budget change times its original
rent. The schedule may increase funding in some states and cut it in others. -/
noncomputable def fundingGain (b : S → ℝ) : ℕ → S → ℝ
  | 0, _ => 0
  | n + 1, t =>
    let p := future m t (prices m n) Prices.capital
    let q := future m t (prices m n) Prices.reserve
    (b t - m.budget t) * rent p q + m.discount * (m.next t).expect (fundingGain b n)

private theorem prices_change (b : S → ℝ) (hb : ∀ t, 0 ≤ b t) (n : ℕ) :
    prices (withBudget m b hb) n s =
      { prices m n s with base := (prices m n s).base + fundingGain m b n s } := by
  induction n generalizing s with
  | zero => simp [prices, fundingGain]
  | succ n ih =>
    have he : (m.next s).expect
        (fun t => (prices m n t).base + fundingGain m b n t) =
        (m.next s).expect (fun t => (prices m n t).base) +
          (m.next s).expect (fundingGain m b n) :=
      (m.next s).expect_add (fun t => (prices m n t).base) (fundingGain m b n)
    rw [prices, prices, fundingGain]
    simp only [future, withBudget] at *
    simp only [ih, he]
    congr 1
    ring

/-- For any two nonnegative budget schedules, the discounted sum of changes
priced at original rents gives the exact difference in optimal returns.
Linearity and the absence of stock ceilings make this valid for finite changes. -/
theorem worth_sub_eq_fundingGain (b : S → ℝ) (hb : ∀ t, 0 ≤ b t) (n : ℕ) :
    worth (prices (withBudget m b hb) n s) K R - worth (prices m n s) K R =
      fundingGain m b n s := by
  rw [prices_change]
  simp only [worth]
  ring

end MathEconLib.Welfare.ClimateCapital
