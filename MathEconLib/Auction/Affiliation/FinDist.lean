/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Auction.Affiliation.FiniteCondExp
public import MathEconLib.ForMathlib.Order.StrongSetOrder
public import MathEconLib.Probability.FinDist.ConditionalExpect
public import MathEconLib.Probability.FinDist.StochasticDominance

/-!
# Conditional payoffs and finite posteriors

On an event of positive probability, the expected payoff under the finite posterior equals the
weighted event average. Strongly ordered events with affiliated mass comparisons therefore give
stochastically ordered posteriors.
-/

@[expose] public section

open Finset MeasureTheory

namespace MathEconLib.Auction.Affiliation

open Probability

/-- On a positive-probability event, a real payoff's posterior expectation is its weighted average
over the event. -/
theorem expect_conditionalOn_eq_condExpOn {α : Type*} [Fintype α]
    (d : FinDist α) (E : Set α) [DecidablePred (· ∈ E)] (hE : 0 < d.probEvent E)
    (g : α → ℝ) :
    (d.conditionalOn E hE).expect g = condExpOn (⇑d) g (univ.filter (· ∈ E)) := by
  rw [FinDist.expect_conditionalOn, FinDist.probEvent_eq_sum_filter, condExpOn, div_eq_inv_mul]
  simp only [smul_eq_mul, mul_comm]

/-- On a finite distributive lattice, strongly ordered events of positive probability have
stochastically ordered posteriors if the mass function satisfies the affiliation inequality for
profiles from the two events. -/
theorem stochasticLE_conditionalOn_of_strongSetLE {α : Type*} [Fintype α] [DistribLattice α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (d : FinDist α) {A B : Set α}
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] (horder : StrongSetLE A B)
    (hmul : ∀ a ∈ A, ∀ b ∈ B, d a * d b ≤ d (a ⊓ b) * d (a ⊔ b))
    (hA : 0 < d.probEvent A) (hB : 0 < d.probEvent B) :
    StochasticLE (d.conditionalOn A hA).toMeasure (d.conditionalOn B hB).toMeasure := by
  apply FinDist.stochasticLE_toMeasure_iff_expect_le.mpr
  intro g hg
  rw [expect_conditionalOn_eq_condExpOn, expect_conditionalOn_eq_condExpOn]
  refine condExpOn_le_condExpOn_of_strongSetLE ?_ (fun x _ ↦ d.nonneg x)
    (hg.monotoneOn _) ?_ ?_ ?_
  · have asSet (E : Set α) [DecidablePred (· ∈ E)] :
        (↑(univ.filter (· ∈ E)) : Set α) = E := by
      ext x
      simp
    simpa only [asSet] using horder
  · intro a ha b hb
    exact hmul a (mem_filter.mp ha).2 b (mem_filter.mp hb).2
  · simpa only [FinDist.probEvent_eq_sum_filter] using hA
  · simpa only [FinDist.probEvent_eq_sum_filter] using hB

end MathEconLib.Auction.Affiliation
