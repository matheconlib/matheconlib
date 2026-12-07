/-
Copyright (c) 2026 Daniel Lyng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Copyright (c) 2026 Sven Benson. All rights reserved.
Authors: Daniel Lyng, Sven Benson
-/
module

public import MathEconLib.ForMathlib.ProbabilityMeasure
public import MathEconLib.Probability.FinDist.ConditionalOn
public import MathEconLib.Probability.FinDist.Expect
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Finite distributions and probability measures

A finite distribution determines a probability mass function and a probability measure. Converting
a probability mass function on a finite type to real-valued masses and back recovers the original
function. Finite expectations agree with Bochner integrals on discrete measurable spaces.

## Main definitions

* `FinDist.toPMF`, `FinDist.ofPMF`: Finite distributions as probability mass functions and
  probability mass functions on finite types as finite distributions.
* `FinDist.toMeasure`: The probability measure with the given masses.

## Main statements

* `FinDist.toPMF_ofPMF`: Converting a probability mass function to real-valued masses and back
  preserves it.
* `FinDist.ofPMF_toPMF`, `FinDist.toPMF_injective`: The converse inverse and faithfulness.
* `FinDist.toPMF_pure`, `FinDist.toPMF_finMixture`: Point masses and mixtures agree with Mathlib.
* `FinDist.toMeasure_apply`, `FinDist.toMeasure_real_apply`: On a measurable event, the induced
  measure is the event probability `probEvent`.
* `FinDist.toMeasure_eq_equivStdSimplex_symm`: The finite distribution and its simplex probability
  measure assign the same mass to every event on a discrete space.
* `FinDist.integrable_toMeasure`: Functions on finite discrete spaces are integrable.
* `FinDist.expect_eq_integral`: Finite expectations agree with integrals.

## Tags

probability, finite distributions, probability measures, expectation
-/

@[expose] public noncomputable section

open BigOperators MeasureTheory

namespace MathEconLib.Probability.FinDist

/-- The probability mass function whose masses are those of the finite distribution. -/
noncomputable def toPMF {α : Type*} [Fintype α] (d : FinDist α) : PMF α where
  val a := ENNReal.ofReal (d.pmf a)
  property := by
    have hsum : HasSum (fun a => ENNReal.ofReal (d.pmf a)) (∑ a, ENNReal.ofReal (d.pmf a)) :=
      hasSum_fintype _
    convert hsum using 1
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => d.nonneg a), d.sum_one]
    simp

/-- A probability mass function on a finite type, expressed as real-valued probability masses. -/
noncomputable def ofPMF {α : Type*} [Fintype α] (p : PMF α) : FinDist α :=
  ⟨fun a ↦ (p a).toReal, fun _ ↦ ENNReal.toReal_nonneg, by
    have hmass_ne_top : ∀ a : α, (p a) ≠ ⊤ :=
      fun a => ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one p a)
    rw [← ENNReal.toReal_sum (fun a _ => hmass_ne_top a)]
    have hsum : (∑ a : α, p a) = 1 := by
      have htsum := p.tsum_coe
      rwa [tsum_fintype] at htsum
    rw [hsum]
    simp⟩

/-- `toPMF` is a left inverse of `ofPMF`. -/
lemma toPMF_ofPMF {α : Type*} [Fintype α] (p : PMF α) :
    FinDist.toPMF (FinDist.ofPMF p) = p := by
  ext a
  simp only [toPMF, ofPMF]
  exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one p a))

/-- Converting a finite distribution to a probability mass function and back preserves it. -/
lemma ofPMF_toPMF {α : Type*} [Fintype α] (d : FinDist α) :
    FinDist.ofPMF d.toPMF = d := by
  apply FinDist.ext
  intro a
  change (ENNReal.ofReal (d.pmf a)).toReal = d.pmf a
  exact ENNReal.toReal_ofReal (d.nonneg a)

/-- The PMF representation faithfully determines a finite distribution. -/
theorem toPMF_injective {α : Type*} [Fintype α] :
    Function.Injective (toPMF : FinDist α → PMF α) :=
  Function.LeftInverse.injective ofPMF_toPMF

/-- Finite point masses agree with Mathlib's PMF point masses. -/
theorem toPMF_pure {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    (FinDist.pure a).toPMF = PMF.pure a := by
  apply PMF.ext
  intro b
  change ENNReal.ofReal ((FinDist.pure a).pmf b) = PMF.pure a b
  rw [FinDist.pure_pmf, PMF.pure_apply]
  by_cases h : a = b
  · subst b
    simp
  · have h' : b ≠ a := Ne.symm h
    simp [h, h']

/-- Finite mixture agrees with Mathlib's probability-mass-function bind operation.
No measurable structure or full-support assumption is required. -/
theorem toPMF_finMixture {α β : Type*} [Fintype α] [Fintype β]
    (d : FinDist α) (P : α → FinDist β) :
    (FinDist.finMixture d P).toPMF = d.toPMF.bind (fun a ↦ (P a).toPMF) := by
  apply PMF.ext
  intro b
  rw [PMF.bind_apply, tsum_fintype]
  change ENNReal.ofReal ((FinDist.finMixture d P).pmf b) =
    ∑ a, ENNReal.ofReal (d.pmf a) * ENNReal.ofReal ((P a).pmf b)
  rw [FinDist.finMixture_pmf, ENNReal.ofReal_sum_of_nonneg
    (fun a _ ↦ mul_nonneg (d.nonneg a) ((P a).nonneg b))]
  exact Finset.sum_congr rfl (fun a _ ↦ ENNReal.ofReal_mul (d.nonneg a))

variable {α : Type*} [Fintype α] [MeasurableSpace α]

/-- The probability measure assigning each measurable event its total probability mass. -/
def toMeasure (d : FinDist α) : Measure α := d.toPMF.toMeasure

/-- The measure induced by a finite distribution is a probability measure. -/
instance (d : FinDist α) : IsProbabilityMeasure d.toMeasure :=
  PMF.toMeasure.isProbabilityMeasure d.toPMF

/-- On a measurable event, the measure induced by a finite distribution is its event probability. -/
theorem toMeasure_apply (d : FinDist α) {e : Set α} [DecidablePred (· ∈ e)]
    (he : MeasurableSet e) : d.toMeasure e = ENNReal.ofReal (d.probEvent e) := by
  rw [toMeasure, PMF.toMeasure_apply _ he, tsum_fintype, probEvent_eq_sum_ite,
    ENNReal.ofReal_sum_of_nonneg fun x _ => by split_ifs <;> simp]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ e
  · rw [Set.indicator_of_mem hx, ite_eq_left hx]
    rfl
  · simp [hx]

/-- On a measurable event, the real-valued measure induced by a finite distribution is its event
probability. -/
theorem toMeasure_real_apply (d : FinDist α) {e : Set α} [DecidablePred (· ∈ e)]
    (he : MeasurableSet e) : d.toMeasure.real e = d.probEvent e := by
  rw [measureReal_def, toMeasure_apply d he, ENNReal.toReal_ofReal (d.probEvent_nonneg e)]

/-- On a finite discrete space, the measure of a finite distribution equals the probability measure
corresponding to its simplex weights. -/
lemma toMeasure_eq_equivStdSimplex_symm [DiscreteMeasurableSpace α] (d : FinDist α) :
    d.toMeasure = (ProbabilityMeasure.equivStdSimplex.symm d : Measure α) := by
  classical
  apply Measure.ext_of_singleton
  intro a
  rw [toMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)]
  change _ = (∑ b, ENNReal.ofReal (d b) • Measure.dirac b) {a}
  simp [toPMF, Set.indicator, eq_comm]
  rfl

/-- Every function from a finite discrete space into a normed additive group is integrable. -/
lemma integrable_toMeasure [MeasurableSingletonClass α] {V : Type*} [NormedAddCommGroup V]
    (d : FinDist α) (f : α → V) :
    Integrable f d.toMeasure := Integrable.of_finite

/-- The integral with respect to a finite distribution is its finite expectation. -/
lemma expect_eq_integral [MeasurableSingletonClass α] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] (d : FinDist α) (f : α → V) :
    d.expect f = ∫ a, f a ∂d.toMeasure := by
  simp only [FinDist.expect, toMeasure]
  rw [PMF.integral_eq_sum]
  congr 1
  ext a
  congr 1
  exact (ENNReal.toReal_ofReal (d.nonneg a)).symm

end MathEconLib.Probability.FinDist
