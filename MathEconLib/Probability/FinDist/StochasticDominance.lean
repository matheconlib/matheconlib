/-
Copyright (c) 2026 Jingyuan Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Authors: Jingyuan Li, Sven Hardy Benson
-/
module

public import MathEconLib.ForMathlib.MeasureTheory.StochasticDominance
public import MathEconLib.Probability.FinDist.Measure

/-!
# First-order stochastic dominance for finite lotteries

A finite lottery `p : FinDist α` on a preordered outcome type is stochastically below `q` when the
induced measures satisfy `StochasticLE p.toMeasure q.toMeasure`. This file characterizes that
relation through event probabilities and finite expectations, with no integrability or
boundedness hypotheses.

## Main statements

* `FinDist.stochasticLE_toMeasure_iff_probEvent_le`: every upper set has weakly larger probability
  under `q`.
* `FinDist.stochasticLE_toMeasure_iff_expect_le`: every monotone utility has a weakly larger
  expectation under `q`.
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

open MeasureTheory Set BigOperators

namespace MathEconLib.Probability.FinDist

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

/-- **Monotone likelihood-ratio sufficient condition.** If the second lottery is obtained
by multiplying the first lottery's masses by an increasing function, then it first-order
stochastically dominates the first. The mass identity includes zero-mass outcomes and
does not require division by a probability or full support. -/
theorem stochasticLE_toMeasure_of_monotone_pmf_mul [LinearOrder α]
    [MeasurableSingletonClass α] {p q : FinDist α} (w : α → ℝ) (hw : Monotone w)
    (hmass : ∀ a, q.pmf a = p.pmf a * w a) :
    StochasticLE p.toMeasure q.toMeasure := by
  rw [stochasticLE_toMeasure_iff_expect_le]
  intro u hu
  have hw_one : p.expect w = 1 := by
    calc
      p.expect w = ∑ a, q.pmf a := by
        simp only [expect_eq_sum, smul_eq_mul, ← hmass]
      _ = 1 := q.sum_one
  have hq : q.expect u = p.expect (fun a ↦ w a * u a) := by
    simp only [expect_eq_sum, smul_eq_mul, hmass, mul_assoc]
  rw [hq]
  simpa only [hw_one, one_mul] using p.mul_expect_le_expect_mul_of_monotone hw hu

/-- **Likelihood-ratio order implies stochastic dominance.** The cross-product criterion
allows the two finite lotteries to have different supports, including disjoint supports.
It uses no division and no positive-mass assumptions.

See Shaked and Shanthikumar (2007), *Stochastic Orders*, Theorem 1.C.1,
[DOI: 10.1007/978-0-387-34675-5](https://doi.org/10.1007/978-0-387-34675-5). -/
theorem stochasticLE_toMeasure_of_pmf_cross_mul [LinearOrder α]
    [MeasurableSingletonClass α] {p q : FinDist α}
    (h : ∀ a b : α, a ≤ b → p.pmf b * q.pmf a ≤ p.pmf a * q.pmf b) :
    StochasticLE p.toMeasure q.toMeasure := by
  rw [stochasticLE_toMeasure_iff_expect_le]
  intro u hu
  have hpair (a b : α) :
      0 ≤ (p.pmf a * q.pmf b - p.pmf b * q.pmf a) * (u b - u a) := by
    rcases le_total a b with hab | hba
    · exact mul_nonneg (sub_nonneg.mpr (h a b hab)) (sub_nonneg.mpr (hu hab))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (h b a hba))
        (sub_nonpos.mpr (hu hba))
  have hsum (r s : FinDist α) :
      (∑ a, ∑ b, r.pmf a * s.pmf b * u b) = s.expect u := by
    calc
      _ = ∑ a, r.pmf a * (∑ b, s.pmf b * u b) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        ring
      _ = (∑ a, r.pmf a) * (∑ b, s.pmf b * u b) :=
        by rw [Finset.sum_mul]
      _ = s.expect u := by
        rw [r.sum_one, one_mul, expect_eq_sum]
        simp only [smul_eq_mul]
  have hswap (r s : FinDist α) :
      (∑ a, ∑ b, r.pmf a * s.pmf b * u a) = r.expect u := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ b, ∑ a, s.pmf b * r.pmf a * u a := by
        apply Finset.sum_congr rfl
        intro b _
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ = r.expect u := hsum s r
  have hnonneg : 0 ≤ ∑ a, ∑ b,
      (p.pmf a * q.pmf b - q.pmf a * p.pmf b) * (u b - u a) := by
    apply Finset.sum_nonneg
    intro a _
    apply Finset.sum_nonneg
    intro b _
    simpa only [mul_comm (q.pmf a) (p.pmf b)] using hpair a b
  simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib] at hnonneg
  rw [hsum p q, hswap p q, hsum q p, hswap q p] at hnonneg
  linarith

end MathEconLib.Probability.FinDist
