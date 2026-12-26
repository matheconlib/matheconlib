/-
Copyright (c) 2026 Daniel Lyng, Bo Cowgill, Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Lyng, Bo Cowgill, Sven Benson
-/
module

public import MathEconLib.ForMathlib.ProbabilityMeasure
public import MathEconLib.Probability.FinDist.ConditionalOn
public import MathEconLib.ForMathlib.Uniform
public import MathEconLib.Probability.FinDist.Expect
public import MathEconLib.Probability.FinDist.Map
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
* `FinDist.ofPMF_toPMF`, `FinDist.toPMF_injective`: The reverse conversion and injectivity.
* `FinDist.toPMF_pure`, `FinDist.toPMF_finMixture`: Agreement with `PMF.pure` and `PMF.bind`.
* `FinDist.toPMF_map`, `FinDist.toMeasure_map`: Pushforwards agree with `PMF.map` and, for
  measurable functions, with `Measure.map`.
* `FinDist.toMeasure_apply`, `FinDist.toMeasure_real_apply`: On a measurable event, the induced
  measure is the event probability `probEvent`.
* `FinDist.toMeasure_singleton`: With measurable singletons, each point gets its mass.
* `FinDist.toMeasure_conditionalOn`: On a measurable event of positive probability, conditioning
  the distribution and then taking its measure gives Mathlib's conditional measure.
* `FinDist.toPMF_uniform`: The finite-distribution and PMF uniform laws agree.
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
  exact ENNReal.toReal_ofReal (d.nonneg a)

/-- The probability mass representation distinguishes finite distributions. -/
lemma toPMF_injective {α : Type*} [Fintype α] :
    Function.Injective (FinDist.toPMF (α := α)) :=
  Function.LeftInverse.injective ofPMF_toPMF

/-- The finite point mass agrees with Mathlib's pure probability mass function. -/
lemma toPMF_pure {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    (FinDist.pure a).toPMF = PMF.pure a := by
  apply PMF.ext
  intro b
  change ENNReal.ofReal ((FinDist.pure a).pmf b) = PMF.pure a b
  rw [pure_pmf, PMF.pure_apply]
  by_cases h : a = b
  · subst b
    simp
  · simp [h, Ne.symm h]

/-- A finite mixture is Mathlib's probability mass bind in the real-mass representation.
No measurable-space assumptions are needed on either finite type. -/
lemma toPMF_finMixture {α β : Type*} [Fintype α] [Fintype β]
    (weights : FinDist α) (rows : α → FinDist β) :
    (FinDist.finMixture weights rows).toPMF =
      weights.toPMF.bind (fun a ↦ (rows a).toPMF) := by
  apply PMF.ext
  intro b
  change ENNReal.ofReal ((FinDist.finMixture weights rows).pmf b) =
    weights.toPMF.bind (fun a ↦ (rows a).toPMF) b
  rw [finMixture_pmf, PMF.bind_apply, tsum_fintype,
    ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ mul_nonneg (weights.nonneg a) ((rows a).nonneg b))]
  apply Finset.sum_congr rfl
  intro a _
  exact ENNReal.ofReal_mul (weights.nonneg a)

/-- The uniform finite distribution induces `PMF.uniformFintype` on the same space. -/
@[simp] lemma toPMF_uniform {α : Type*} [Fintype α] [Nonempty α] :
    (FinDist.uniform (α := α)).toPMF = PMF.uniformFintype α := by
  ext a
  rw [PMF.uniformFintype_apply]
  change ENNReal.ofReal ((FinDist.uniform (α := α)).pmf a) = _
  rw [uniform_pmf, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Fintype.card_pos)]
  simp

/-- The finite pushforward agrees with Mathlib's `PMF.map`. No measurable-space assumptions are
needed on either finite type. -/
lemma toPMF_map {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (d : FinDist α)
    (f : α → β) : (d.map f).toPMF = d.toPMF.map f := by
  rw [map, toPMF_finMixture]
  simp_rw [toPMF_pure]
  rfl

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

/-- With measurable singletons, the measure induced by a finite distribution gives each point its
mass. -/
theorem toMeasure_singleton [MeasurableSingletonClass α] (d : FinDist α) (a : α) :
    d.toMeasure {a} = ENNReal.ofReal (d a) := by
  rw [toMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)]
  rfl

/-- On a measurable event of positive probability, the measure induced by the conditional
distribution is Mathlib's conditional measure `ProbabilityTheory.cond`. The positive-mass guard is
needed: on a null event, `conditionalOnOrSelf` returns the prior, while `ProbabilityTheory.cond`
returns the zero measure. -/
theorem toMeasure_conditionalOn (d : FinDist α) {A : Set α} [DecidablePred (· ∈ A)]
    (hA : MeasurableSet A) (hpos : 0 < d.probEvent A) :
    (d.conditionalOn A hpos).toMeasure = ProbabilityTheory.cond d.toMeasure A := by
  classical
  ext B hB
  rw [ProbabilityTheory.cond_apply hA, toMeasure_apply _ hB, probEvent_conditionalOn d A B hpos,
    toMeasure_apply d hA, toMeasure_apply d (hA.inter hB), ENNReal.ofReal_div_of_pos hpos,
    ENNReal.div_eq_inv_mul]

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

/-- For a measurable function, the measure of the finite pushforward is the pushforward of the
measure. -/
theorem toMeasure_map {β : Type*} [Fintype β] [DecidableEq β] [MeasurableSpace β]
    (d : FinDist α) {f : α → β} (hf : Measurable f) :
    (d.map f).toMeasure = d.toMeasure.map f := by
  rw [toMeasure, toMeasure, toPMF_map, PMF.toMeasure_map _ _ hf]

end MathEconLib.Probability.FinDist
