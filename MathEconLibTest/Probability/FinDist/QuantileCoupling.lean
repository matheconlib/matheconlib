/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import MathEconLib.Probability.FinDist.QuantileCoupling
import MathEconLib.Probability.FinDist.StochasticDominance

/-! # Quantile marginals, stochastic order and sharp transport cost -/

open MathEconLib MathEconLib.Probability

variable {α : Type*} [Fintype α] [LinearOrder α] (p q : FinDist α)

example : (p.quantileCoupling q).map Prod.fst = p ∧ (p.quantileCoupling q).map Prod.snd = q :=
  ⟨p.quantileCoupling_fst q, p.quantileCoupling_snd q⟩

example [MeasurableSpace α] [MeasurableSingletonClass α] :
    StochasticLE p.toMeasure q.toMeasure ↔
      ∀ i j, 0 < p.quantileCoupling q (i, j) → i ≤ j :=
  FinDist.stochasticLE_toMeasure_iff_expect_le.trans (p.expect_le_iff_quantileCoupling_ordered q)

example (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (c : FinDist (α × α))
    (hr : ∀ i, ∑ j, c (i, j) = p i) (hc : ∀ j, ∑ i, c (i, j) = q j) :
    (∑ a, w a * |p.belowMass a - q.belowMass a|) ≤ c.lineCost w := by
  rw [← p.quantile_lineCost q]
  exact p.quantile_optimal q w hw c hr hc
