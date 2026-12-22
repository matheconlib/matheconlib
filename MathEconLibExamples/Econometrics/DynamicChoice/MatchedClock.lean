/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.DynamicChoice.TimedDemand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A timing equivalence at decision opportunities

Fix the discount rate, a constant flow between decisions and the same
conditional next-state row at each decision. Matching the Laplace transform
of the waiting time at the discount rate then matches both payoffs and
continuations. This comparison holds at every price quote. Calendar-time
transaction counts and observed waiting times can still distinguish the clocks.
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability
open scoped NNReal

namespace MathEconLib.Examples.Econometrics.DynamicChoice

namespace Clock

/-- The fixed delay with the same expected discount as an exponential wait. -/
def equivalentDelay (rate ρ : ℝ) : ℝ := -Real.log (rate / (rate + ρ)) / ρ

variable {rate ρ : ℝ}

theorem equivalentDelay_pos (hr : 0 < rate) (hρ : 0 < ρ) :
    0 < equivalentDelay rate ρ := by
  have hp := add_pos hr hρ
  exact div_pos (neg_pos.mpr (Real.log_neg (div_pos hr hp)
    ((div_lt_one hp).mpr (lt_add_of_pos_right _ hρ)))) hρ

theorem matched_discount (hr : 0 < rate) (hρ : 0 < ρ) :
    deterministicDiscount ρ (equivalentDelay rate ρ) = exponentialContinuation rate ρ := by
  rw [exponentialContinuation_eq (add_pos hr hρ), deterministicDiscount, equivalentDelay,
    show -ρ * (-Real.log (rate / (rate + ρ)) / ρ) = Real.log (rate / (rate + ρ)) by
      field_simp, Real.exp_log (div_pos hr (add_pos hr hρ))]

theorem matched_flow (hr : 0 < rate) (hρ : 0 < ρ) :
    deterministicFlow ρ (equivalentDelay rate ρ) = exponentialFlow rate ρ := by
  have hp := add_pos hr hρ
  rw [deterministicFlow_eq hρ (equivalentDelay_pos hr hρ).le, matched_discount hr hρ,
    exponentialContinuation_eq hp, exponentialFlow_eq hp]
  field_simp
  ring

end Clock

namespace TimedDemand.Primitives

variable {H S P A Y I : Type*} [Fintype H] [Fintype S] [Fintype A]
    (M : Primitives H S P A Y) {rate ρ : ℝ}

/-- Equality of the entire demand specification, including off-policy responses.
The aggregation function must be held fixed at the decision frequency. -/
theorem same_demand (hr : 0 < rate) (hρ : 0 < ρ) :
    M.deterministic ρ (Clock.equivalentDelay rate ρ) = M.exponential rate ρ := by
  rw [deterministic, exponential, Clock.matched_flow hr hρ, Clock.matched_discount hr hρ]

/-- Hold the supply primitives fixed in decision time. The two clocks support
exactly the same joint conditions for each candidate, even with multiplicity. -/
theorem same_candidates (hr : 0 < rate) (hρ : 0 < ρ)
    (F : Supply.Primitives I S P Y) (π : S → P) (V : I → S → ℝ) (v : H × S → ℝ) :
    (M.deterministic ρ (Clock.equivalentDelay rate ρ)).IsConsistent F π V v ↔
      (M.exponential rate ρ).IsConsistent F π V v := by
  rw [M.same_demand hr hρ]

end TimedDemand.Primitives

end MathEconLib.Examples.Econometrics.DynamicChoice
