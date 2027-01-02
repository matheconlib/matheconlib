/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.DynamicChoice.MatchedClock
public import MathEconLibExamples.Econometrics.DynamicChoice.RepurchaseMarket
public import MathEconLib.Probability.FinDist.Map

/-!
# Changing the clock for durable purchases

The price is paid once. The installed holding supplies utility until the next
decision. For a probability transition the clock model gives exactly posted
repurchase demand with a rescaled flow and discount. Signed extrapolation
remains available in the separate algebraic grid model.
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability
open scoped NNReal

namespace MathEconLib.Examples.Econometrics.DynamicChoice

open MathEconLib.Examples.Econometrics

namespace Repurchase

variable {S H J Price : Type*} [Fintype S] [Fintype H] [Fintype J] [Nonempty J]
    [DecidableEq H] [DecidableEq S]
    (row : S → FinDist S) (flow : H → ℝ) (install : S → J → H)
    (cost : S → Price → J → ℝ) (weights : S → FinDist H)

/-- Push the market transition into the joint state of the post-choice holding
and tomorrow's market. The one-time payment is independent of the delay. -/
def timed : TimedDemand.Primitives H S Price (Option J) (FinDist (Option J)) where
  setup hi p := indices 0 (fun j => -cost hi.2 p j)
  flowRate hi _ a := flow (a.elim hi.1 (install hi.2))
  row hi _ a := (row hi.2).map (fun t => (a.elim hi.1 (install hi.2), t))
  rule _ _ := logitRule _
  aggregate i _ law := Demand.shares (weights i) law

/-- Any pair of clock weights can use the original product and sales formulas. -/
theorem timed_eq_posted (w β : ℝ) :
    (timed row flow install cost weights).demand w β =
      posted β (fun i j => row i j) (fun h => w * flow h) install cost weights := by
  unfold TimedDemand.Primitives.demand timed posted
  congr 1
  · funext hi p a
    cases a <;> simp [indices, sub_eq_add_neg, add_comm]
  · funext hi p a v
    rw [FinDist.expect_map]
    rfl

/-- A Poisson opportunity model reduces to the original replacement equations.
Only the flow rate is rescaled. Purchase payments remain single charges. -/
theorem exponential_eq_posted {rate ρ : ℝ} (hr : 0 < rate) (hρ : 0 < ρ) :
    (timed row flow install cost weights).exponential rate ρ =
      posted (rate / (rate + ρ)) (fun i j => row i j)
        (fun h => (1 / (rate + ρ)) * flow h) install cost weights := by
  rw [TimedDemand.Primitives.exponential, timed_eq_posted,
    Clock.exponentialFlow_eq (add_pos hr hρ), Clock.exponentialContinuation_eq (add_pos hr hρ)]

end Repurchase

end MathEconLib.Examples.Econometrics.DynamicChoice
