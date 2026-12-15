/-
Copyright (c) 2026 Jingyuan Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingyuan Li
-/
module

public import MathEconLib.ForMathlib.MeasureTheory.StochasticDominance
public import MathEconLib.Probability.FinDist.OutcomeLaw

/-!
# First-order stochastic dominance for finite lotteries

A finite lottery `p : FinDist α` on a preordered outcome type is stochastically below `q` when the
induced measures satisfy `StochasticLE p.toMeasure q.toMeasure`. This file characterizes that
relation through event probabilities and finite expectations, with no integrability or
boundedness hypotheses. Finite lotteries with real payoff maps can also be compared through their
payoff laws.

## Main statements

* `FinDist.stochasticLE_toMeasure_iff_probEvent_le`: every upper set has weakly larger probability
  under `q`.
* `FinDist.stochasticLE_toMeasure_iff_expect_le`: every monotone utility has a weakly larger
  expectation under `q`.
* `FinDist.stochasticLE_outcomeLaw_iff_expect_le`: real payoff laws are stochastically ordered when
  every monotone utility has a weakly larger expectation under the second lottery.
* `FinDist.stochasticLE_toMeasure_iff_probEvent_Iic_le`: on a finite linear order, the CDF of `q`
  lies below the CDF of `p`, `q.probEvent (Iic a) ≤ p.probEvent (Iic a)`.
* `FinDist.stochasticLE_toMeasure_pure_iff`: sure outcomes are ordered as the outcomes.
* `FinDist.stochasticLE_toMeasure_mixture`: same-weight mixtures preserve the order.

## Implementation notes

The results use `StochasticLE p.toMeasure q.toMeasure` directly rather than a separate predicate on
`FinDist`. Event probabilities are related to the induced measure by `FinDist.toMeasure_apply`
and `FinDist.toMeasure_real_apply` in `MathEconLib.Probability.FinDist.Measure`. The outcome type
carries `[MeasurableSingletonClass α]`, so every event is measurable. The expected-utility
equivalence combines `FinDist.expect_eq_integral` with
`StochasticLE.integral_le` and `StochasticLE.of_forall_integral_le`.

## Tags

stochastic dominance, finite lottery, expected utility
-/

@[expose] public section

open MeasureTheory Set

namespace MathEconLib.Probability.FinDist

/-- The real payoff law of `p` under `x` is stochastically below that of `q` under `y` if and only
if every monotone utility has a weakly larger expectation under `q`. The labels may differ. -/
theorem stochasticLE_outcomeLaw_iff_expect_le {α β : Type*} [Fintype α] [Fintype β]
    (p : FinDist α) (q : FinDist β) (x : α → ℝ) (y : β → ℝ) :
    StochasticLE (p.outcomeLaw x : Measure ℝ) (q.outcomeLaw y : Measure ℝ) ↔
      ∀ u : ℝ → ℝ, Monotone u → p.expect (u ∘ x) ≤ q.expect (u ∘ y) := by
  constructor
  · intro h u hu
    rw [← integral_outcomeLaw p x u, ← integral_outcomeLaw q y u]
    exact h.integral_le hu.measurable hu (integrable_outcomeLaw p x u) (integrable_outcomeLaw q y u)
  · intro h
    refine stochasticLE_iff_forall_integral_le_of_real.mpr fun u hu _ ↦ ?_
    rw [integral_outcomeLaw p x u, integral_outcomeLaw q y u]
    exact h u hu

variable {α : Type*} [Fintype α] [MeasurableSpace α]

section Preorder

variable [Preorder α] [MeasurableSingletonClass α] {p q : FinDist α}

/-- **Upper-set characterization.** A finite lottery `p` is stochastically below `q` if and only if
every upper set of outcomes has weakly larger probability under `q`. -/
theorem stochasticLE_toMeasure_iff_probEvent_le :
    StochasticLE p.toMeasure q.toMeasure ↔
      ∀ (s : Set α) [DecidablePred (· ∈ s)], IsUpperSet s → p.probEvent s ≤ q.probEvent s := by
  constructor
  · intro h s _ hup
    have hs : MeasurableSet s := s.toFinite.measurableSet
    rw [← toMeasure_real_apply p hs, ← toMeasure_real_apply q hs]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (h hs hup)
  · intro h s hs hup
    classical
    rw [toMeasure_apply p hs, toMeasure_apply q hs]
    exact ENNReal.ofReal_le_ofReal (h s hup)

/-- **Expected-utility characterization.** A finite lottery `p` is stochastically below `q` if and
only if every monotone utility has a weakly larger expectation under `q`. -/
theorem stochasticLE_toMeasure_iff_expect_le :
    StochasticLE p.toMeasure q.toMeasure ↔ ∀ u : α → ℝ, Monotone u → p.expect u ≤ q.expect u := by
  constructor
  · intro h u hu
    rw [expect_eq_integral p u, expect_eq_integral q u]
    exact h.integral_le (measurable_of_finite u) hu (integrable_toMeasure p u)
      (integrable_toMeasure q u)
  · intro h
    refine StochasticLE.of_forall_integral_le fun u _ hu _ => ?_
    rw [← expect_eq_integral p u, ← expect_eq_integral q u]
    exact h u hu

/-- Sure outcomes are stochastically ordered exactly as the outcomes. -/
theorem stochasticLE_toMeasure_pure_iff [DecidableEq α] {a b : α} :
    StochasticLE (pure a).toMeasure (pure b).toMeasure ↔ a ≤ b := by
  classical
  rw [stochasticLE_toMeasure_iff_expect_le]
  simp only [expect_pure]
  refine ⟨fun h => ?_, fun hab u hu => hu hab⟩
  have hmono : Monotone fun x : α => if a ≤ x then (1 : ℝ) else 0 := by
    intro x y hxy
    by_cases hx : a ≤ x
    · simp [hx, hx.trans hxy]
    · by_cases hy : a ≤ y <;> simp [hx, hy]
  have hle := h _ hmono
  by_contra hab
  simp [hab] at hle
  norm_num at hle

/-- Mixing with the same weight preserves stochastic dominance. -/
theorem stochasticLE_toMeasure_mixture {p₁ p₂ q₁ q₂ : FinDist α} (t : unitInterval)
    (h₁ : StochasticLE p₁.toMeasure q₁.toMeasure) (h₂ : StochasticLE p₂.toMeasure q₂.toMeasure) :
    StochasticLE (mixture t p₁ p₂).toMeasure (mixture t q₁ q₂).toMeasure := by
  rw [stochasticLE_toMeasure_iff_expect_le] at h₁ h₂ ⊢
  intro u hu
  simp only [expect_mixture, smul_eq_mul]
  have ht : 0 ≤ (1 : ℝ) - t := by linarith [t.2.2]
  exact add_le_add (mul_le_mul_of_nonneg_left (h₁ u hu) t.2.1)
    (mul_le_mul_of_nonneg_left (h₂ u hu) ht)

end Preorder

/-- **CDF characterization on a finite linear order.** A finite lottery `p` is stochastically below
`q` if and only if every closed lower ray has weakly larger probability under `p`: the CDF of `q`
lies below the CDF of `p`. -/
theorem stochasticLE_toMeasure_iff_probEvent_Iic_le [LinearOrder α] [MeasurableSingletonClass α]
    {p q : FinDist α} :
    StochasticLE p.toMeasure q.toMeasure ↔ ∀ a, q.probEvent (Iic a) ≤ p.probEvent (Iic a) := by
  rw [stochasticLE_iff_forall_measure_Iic_le_of_finite]
  refine forall_congr' fun a => ?_
  have hs : MeasurableSet (Iic a) := (Iic a).toFinite.measurableSet
  rw [toMeasure_apply q hs, toMeasure_apply p hs]
  exact ENNReal.ofReal_le_ofReal_iff (p.probEvent_nonneg _)

end MathEconLib.Probability.FinDist
