/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.StochasticDominance

/-!
# Stochastic dominance under finite transitions

A transition is represented by its existing rows `P : ι → FinDist α`. A row family is
stochastically increasing precisely when the expectation of each increasing real payoff is
increasing in the row index. Finite mixtures preserve rowwise dominance, and a stochastically
increasing transition preserves dominance of the initial laws at every finite horizon.

No new distribution, transition, order or value-function carrier is introduced.

## Main statements

* `FinDist.monotone_expect_iff_stochasticLE_rows`: the order-preserving expectation operator.
* `FinDist.stochasticLE_toMeasure_finMixture`: common-weight mixtures preserve dominance.
* `FinDist.stochasticLE_toMeasure_finMixture_of_monotone`: ordered initial laws stay ordered
  after a stochastically increasing transition.
* `FinDist.stochasticLE_toMeasure_iterate_finMixture`: the same comparison at every horizon.

## Tags

stochastic dominance, finite transitions, monotone comparative statics
-/

@[expose] public section

open MeasureTheory BigOperators

namespace MathEconLib.Probability.FinDist

variable {α : Type*} [Fintype α] [MeasurableSpace α] [Preorder α]
  [MeasurableSingletonClass α]

/-- A row family is stochastically increasing exactly when it preserves monotonicity of every
increasing real continuation payoff. The index type need not be finite or measurable. -/
theorem monotone_expect_iff_stochasticLE_rows {ι : Type*} [Preorder ι]
    (P : ι → FinDist α) :
    (∀ u : α → ℝ, Monotone u → Monotone (fun i ↦ (P i).expect u)) ↔
      ∀ i j : ι, i ≤ j → StochasticLE (P i).toMeasure (P j).toMeasure := by
  constructor
  · intro h i j hij
    apply stochasticLE_toMeasure_iff_expect_le.2
    intro u hu
    exact h u hu hij
  · intro h u hu i j hij
    exact stochasticLE_toMeasure_iff_expect_le.1 (h i j hij) u hu

/-- Finite mixtures with common weights preserve rowwise stochastic dominance.
The mixing index need not carry an order or a measurable space. -/
theorem stochasticLE_toMeasure_finMixture {ι : Type*} [Fintype ι]
    (d : FinDist ι) {P Q : ι → FinDist α}
    (h : ∀ i, StochasticLE (P i).toMeasure (Q i).toMeasure) :
    StochasticLE (finMixture d P).toMeasure (finMixture d Q).toMeasure := by
  rw [stochasticLE_toMeasure_iff_expect_le]
  intro u hu
  rw [expect_finMixture, expect_finMixture]
  exact d.expect_mono _ _ (fun i ↦ stochasticLE_toMeasure_iff_expect_le.1 (h i) u hu)

/-- A stochastically increasing transition preserves stochastic dominance of the initial laws.
The source and destination types can differ. -/
theorem stochasticLE_toMeasure_finMixture_of_monotone {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [Preorder ι] [MeasurableSingletonClass ι]
    {p q : FinDist ι} (h : StochasticLE p.toMeasure q.toMeasure)
    (P : ι → FinDist α)
    (hP : ∀ i j : ι, i ≤ j → StochasticLE (P i).toMeasure (P j).toMeasure) :
    StochasticLE (finMixture p P).toMeasure (finMixture q P).toMeasure := by
  rw [stochasticLE_toMeasure_iff_expect_le]
  intro u hu
  rw [expect_finMixture, expect_finMixture]
  exact stochasticLE_toMeasure_iff_expect_le.1 h _
    ((monotone_expect_iff_stochasticLE_rows P).2 hP u hu)

/-- Composing two stochastically increasing row families gives stochastically increasing
rows. The intermediate and destination types may differ. -/
theorem stochasticLE_toMeasure_finMixture_comp_of_monotone {ι β : Type*} [Preorder ι]
    [Fintype β] [MeasurableSpace β] [Preorder β] [MeasurableSingletonClass β]
    (P : ι → FinDist β) (Q : β → FinDist α)
    (hP : ∀ i j, i ≤ j → StochasticLE (P i).toMeasure (P j).toMeasure)
    (hQ : ∀ i j, i ≤ j → StochasticLE (Q i).toMeasure (Q j).toMeasure) :
    ∀ i j, i ≤ j →
      StochasticLE (finMixture (P i) Q).toMeasure (finMixture (P j) Q).toMeasure :=
  fun i j hij ↦ stochasticLE_toMeasure_finMixture_of_monotone (hP i j hij) Q hQ

/-- Under a stochastically increasing transition on a finite state space, stochastic dominance
of initial laws is preserved after every finite number of transitions, including zero.
No irreducibility, stationarity, or convergence assumption is needed. -/
theorem stochasticLE_toMeasure_iterate_finMixture {p q : FinDist α}
    (h : StochasticLE p.toMeasure q.toMeasure) (P : α → FinDist α)
    (hP : ∀ i j : α, i ≤ j → StochasticLE (P i).toMeasure (P j).toMeasure)
    (n : ℕ) :
    StochasticLE (((fun d : FinDist α ↦ finMixture d P)^[n]) p).toMeasure
      (((fun d : FinDist α ↦ finMixture d P)^[n]) q).toMeasure := by
  induction n with
  | zero => exact h
  | succ n ih =>
      simp only [Function.iterate_succ_apply']
      exact stochasticLE_toMeasure_finMixture_of_monotone ih P hP

end MathEconLib.Probability.FinDist
