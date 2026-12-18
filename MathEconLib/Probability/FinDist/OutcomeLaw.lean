/-
Copyright (c) 2026 Siyang Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Siyang Liu
-/
module

public import MathEconLib.Probability.FinDist.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The law of a finite lottery on the real line

A finite distribution `d : FinDist α` with real outcomes `x : α → ℝ` induces a probability law on
`ℝ`, which puts mass `d.pmf a` at the outcome `x a`. Labels with the same outcome add their masses,
and labels of zero mass contribute nothing.

## Main definitions

* `FinDist.outcomeLaw`: the law `∑ a, d.pmf a • δ (x a)` as a `ProbabilityMeasure ℝ`.

## Main statements

* `FinDist.map_toMeasure_eq_outcomeLaw`: on a discrete label space, the law is the pushforward of
  `d.toMeasure` along `x`.
* `FinDist.integrable_outcomeLaw`, `FinDist.integral_outcomeLaw`: every function `u : ℝ → ℝ` is
  integrable against the law, and its integral is the finite expectation `d.expect (u ∘ x)`.
* `FinDist.ae_outcomeLaw_iff`: a property holds almost surely under the law exactly when it holds
  at every outcome of positive probability.

## Implementation notes

The law is defined as a finite sum of point masses, so no measurable structure on the label type
is needed. No regularity of `u` is assumed in the integral statements: the law is carried by
finitely many points, and singletons of `ℝ` are measurable.

## Tags

probability, finite distributions, pushforward, expectation
-/

@[expose] public noncomputable section

open MeasureTheory

namespace MathEconLib.Probability.FinDist

variable {α : Type*} [Fintype α]

/-- The law on `ℝ` of a finite lottery: mass `d.pmf a` at the outcome `x a`. -/
def outcomeLaw (d : FinDist α) (x : α → ℝ) : ProbabilityMeasure ℝ :=
  ⟨∑ a, ENNReal.ofReal (d.pmf a) • Measure.dirac (x a), by
    refine ⟨?_⟩
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ d.nonneg a, d.sum_one, ENNReal.ofReal_one]⟩

/-- The measure underlying `outcomeLaw` is the finite sum of weighted point masses. -/
lemma toMeasure_outcomeLaw (d : FinDist α) (x : α → ℝ) :
    (d.outcomeLaw x : Measure ℝ) = ∑ a, ENNReal.ofReal (d.pmf a) • Measure.dirac (x a) :=
  rfl

/-- On a discrete label space, the law of a finite lottery is the pushforward of its measure along
the outcome map. -/
lemma map_toMeasure_eq_outcomeLaw [MeasurableSpace α] [DiscreteMeasurableSpace α] (d : FinDist α)
    (x : α → ℝ) : Measure.map x d.toMeasure = (d.outcomeLaw x : Measure ℝ) := by
  classical
  have hd : d.toMeasure = ∑ a, ENNReal.ofReal (d.pmf a) • Measure.dirac a := by
    apply Measure.ext_of_singleton
    intro a
    rw [toMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)]
    simp [toPMF, Set.indicator, eq_comm]
    rfl
  have hx : Measurable x := measurable_of_finite x
  ext s hs
  rw [Measure.map_apply hx hs, hd, toMeasure_outcomeLaw]
  simp [Measure.dirac_apply' _ hs, Measure.dirac_apply' _ (hx hs), Set.indicator]

/-- Every real function is integrable against the law of a finite lottery. No measurability or
boundedness is assumed. -/
lemma integrable_outcomeLaw (d : FinDist α) (x : α → ℝ) (u : ℝ → ℝ) :
    Integrable u (d.outcomeLaw x : Measure ℝ) :=
  integrable_finsetSum_measure.mpr fun _ _ ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- The integral against the law of a finite lottery is the finite expectation of the composed
function. No measurability or boundedness is assumed. -/
lemma integral_outcomeLaw (d : FinDist α) (x : α → ℝ) (u : ℝ → ℝ) :
    ∫ t, u t ∂(d.outcomeLaw x : Measure ℝ) = d.expect (u ∘ x) := by
  rw [toMeasure_outcomeLaw, integral_finsetSum_measure fun _ _ ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  simp [expect, integral_smul_measure]

/-- The mean of the law of a finite lottery is its finite expected outcome. -/
lemma integral_id_outcomeLaw (d : FinDist α) (x : α → ℝ) :
    ∫ t, t ∂(d.outcomeLaw x : Measure ℝ) = d.expect x :=
  integral_outcomeLaw d x fun t ↦ t

/-- A set carries the law of a finite lottery exactly when it contains every outcome of positive
probability. Outcomes of zero probability are unrestricted, and the set need not be measurable. -/
lemma ae_outcomeLaw_iff (d : FinDist α) (x : α → ℝ) (s : Set ℝ) :
    (∀ᵐ t ∂(d.outcomeLaw x : Measure ℝ), t ∈ s) ↔ ∀ a, 0 < d.pmf a → x a ∈ s := by
  classical
  rw [ae_iff, toMeasure_outcomeLaw]
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_eq_zero_iff, Finset.mem_univ, true_imp_iff, mul_eq_zero,
    ENNReal.ofReal_eq_zero, Measure.dirac_apply, Set.indicator_apply_eq_zero, Set.mem_ofPred_eq,
    Pi.one_apply, one_ne_zero, imp_false, not_not]
  exact forall_congr' fun a ↦ by rw [← not_lt]; tauto

end MathEconLib.Probability.FinDist
