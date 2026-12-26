/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.DynamicChoice.Market
public import MathEconLibExamples.Econometrics.DynamicChoice.Timing

/-!
# Clock weights for quoted demand

Setup payoffs, constant flows, transitions, choice rules, and aggregation may
depend on the current quote. Common flow and continuation weights select the
consumer's decision clock. Factorizing the discounted transition through a
stochastic row has the timing interpretation documented in `Timing`.
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability
open scoped NNReal

namespace MathEconLib.Examples.Econometrics.DynamicChoice.TimedDemand

variable {H S P A Y : Type*} [Fintype H] [Fintype S] [Fintype A]

/-- Quoted consumer primitives shared by the alternative timing specifications. -/
structure Primitives (H S P A Y : Type*) [Fintype H] [Fintype S] [Fintype A] where
  /-- Immediate lump sum at this quote, such as a durable purchase payment. -/
  setup : H × S → P → A → ℝ
  /-- Utility per unit time while the current action remains in effect. -/
  flowRate : H × S → P → A → ℝ
  /-- Post-decision distribution of private and public states. -/
  row : H × S → P → A → FinDist (H × S)
  /-- Compatible valuation and action probabilities at this quote. -/
  rule : H × S → P → ChoiceRule A
  /-- Outcome delivered to firms at a decision opportunity. -/
  aggregate : S → P → (H → FinDist A) → Y

namespace Primitives

variable (M : Primitives H S P A Y)

/-- Quoted demand for the chosen common flow and continuation weights. -/
def demand (flowWeight discount : ℝ) : Demand H S P A Y where
  reward x p a := M.setup x p a + flowWeight * M.flowRate x p a
  future x p a v := discount * (M.row x p a).expect v
  rule := M.rule
  aggregate := M.aggregate

/-- The timing model conditional on the candidate quote policy. -/
def model (π : S → P) (flowWeight discount : ℝ) : Timing.Model (H × S) A where
  setup x := M.setup x (π x.2)
  flowRate x := M.flowRate x (π x.2)
  row x := M.row x (π x.2)
  surplus x := (M.rule x (π x.2)).surplus
  flowWeight := flowWeight
  discount := discount

theorem problem_eq_model (π : S → P) (flowWeight discount : ℝ) :
    (M.demand flowWeight discount).problem π =
      (M.model π flowWeight discount).problem := rfl

theorem bound (π : S → P) (flowWeight : ℝ) {discount : ℝ} (h : 0 ≤ discount) :
    ((M.demand flowWeight discount).problem π).Bound ⟨discount, h⟩ :=
  (M.model π flowWeight discount).bound h

/-- A common deterministic interval between consumer decisions. -/
def deterministic (ρ Δ : ℝ) : Demand H S P A Y :=
  M.demand (Clock.deterministicFlow ρ Δ) (Clock.deterministicDiscount ρ Δ)

/-- A common independent exponential clock for consumer decision opportunities. -/
def exponential (rate ρ : ℝ) : Demand H S P A Y :=
  M.demand (Clock.exponentialFlow rate ρ) (Clock.exponentialContinuation rate ρ)

theorem deterministic_contracts (π : S → P) {ρ Δ : ℝ}
    (hρ : 0 < ρ) (hΔ : 0 < Δ) :
    ContractingWith
      ⟨Clock.deterministicDiscount ρ Δ, (Clock.deterministicDiscount_pos ρ Δ).le⟩
      ((M.deterministic ρ Δ).problem π).step :=
  ((M.deterministic ρ Δ).problem π).contracts
    (Clock.deterministicDiscount_lt_one hρ hΔ)
    (M.bound π _ (Clock.deterministicDiscount_pos ρ Δ).le)

theorem exponential_contracts (π : S → P) {rate ρ : ℝ}
    (hrate : 0 < rate) (hρ : 0 < ρ) :
    ContractingWith
      ⟨Clock.exponentialContinuation rate ρ, (Clock.exponentialContinuation_pos hrate hρ).le⟩
      ((M.exponential rate ρ).problem π).step :=
  ((M.exponential rate ρ).problem π).contracts
    (Clock.exponentialContinuation_lt_one hrate hρ)
    (M.bound π _ (Clock.exponentialContinuation_pos hrate hρ).le)

end Primitives

end MathEconLib.Examples.Econometrics.DynamicChoice.TimedDemand
