/-
Copyright (c) 2026 Jingyuan Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingyuan Li
-/
module

public import Mathlib.MeasureTheory.Integral.Layercake

/-!
# First-order stochastic dominance

On a preordered measurable space, a measure `μ` is stochastically below a measure `ν` when every
measurable upper set has at least as much `ν`-mass as `μ`-mass. On the real line, the measurable
upper sets include the open and closed upper rays, so this is the usual comparison of upper tails.
The same definition applies to distributions on any ordered outcome space, such as finite
lotteries or vectors of payoffs.

The main result is the expected-utility comparison: if `μ` is stochastically below `ν`, then every
measurable, monotone, real-valued function that is integrable under both probability measures has
a weakly larger expectation under `ν`. The proof splits the function into positive and negative
parts and applies the layer cake formula to each. The superlevel sets of the positive part are
upper sets. The superlevel sets of the negative part are lower sets, whose complements are upper
sets, so the comparison reverses for the negative part. Conversely, testing indicators of
measurable upper sets recovers the order from expected-utility comparisons for bounded utilities.

## Main definitions

* `MathEconLib.StochasticLE`: `μ` is stochastically below `ν`.

## Main statements

* `MathEconLib.StochasticLE.refl`, `MathEconLib.StochasticLE.trans`: the order is a preorder on
  measures.
* `MathEconLib.StochasticLE.measure_le_of_isLowerSet`: for probability measures, the comparison
  reverses on measurable lower sets.
* `MathEconLib.StochasticLE.lintegral_ofReal_le`: positive parts of monotone functions have larger
  Lebesgue integrals under the dominating measure.
* `MathEconLib.StochasticLE.integral_le`: monotone integrable functions have larger expectations
  under the dominating probability measure.
* `MathEconLib.StochasticLE.of_forall_integral_le`: conversely, larger expectations for every
  bounded measurable monotone function imply stochastic dominance.
* `MathEconLib.StochasticLE.iff_forall_integral_le`: for probability measures, stochastic
  dominance is equivalent to larger expectations for every bounded measurable monotone function.
* `MathEconLib.StochasticLE.map`: stochastic dominance is preserved by measurable monotone maps.

## Implementation notes

`StochasticLE μ ν` puts the smaller measure first, matching `LikelihoodRatioLE p q`. The definition
is a plain predicate on `Measure α`; the probability results assume `IsProbabilityMeasure`, and
bundled `ProbabilityMeasure` values can use the coercion to `Measure`.

The results adapt the one-dimensional expected-utility characterization in the SDLean development
by Jingyuan Li (https://github.com/jingyuanli-hk/SDLean) to measures on a preordered space.

## References

* Josef Hadar and William R. Russell (1969), *Rules for Ordering Uncertain Prospects*,
  *American Economic Review* **59**(1), 25–34.
* Moshe Shaked and J. George Shanthikumar (2007), *Stochastic Orders*, Springer, Section 1.A
  and Section 6.B. [DOI: 10.1007/978-0-387-34675-5](https://doi.org/10.1007/978-0-387-34675-5).

## Tags

stochastic dominance, stochastic order, first-order stochastic dominance, expected utility
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace MathEconLib

variable {α : Type*} [MeasurableSpace α]

/-- `StochasticLE μ ν` means that `μ` is stochastically below `ν`: every measurable upper set has
at least as much mass under `ν` as under `μ`. -/
def StochasticLE [Preorder α] (μ ν : Measure α) : Prop :=
  ∀ ⦃s : Set α⦄, MeasurableSet s → IsUpperSet s → μ s ≤ ν s

/-- Layer cake comparison: if every superlevel set of the positive part of `g` has at least as
much mass under `ν` as under `μ`, then so does the Lebesgue integral of the positive part. -/
private theorem lintegral_ofReal_le_of_forall_measure_le {μ ν : Measure α} {g : α → ℝ}
    (hg : Measurable g)
    (hle : ∀ t : ℝ, μ {a | t < max (g a) 0} ≤ ν {a | t < max (g a) 0}) :
    ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂ν := by
  have hpos : ∀ x, ENNReal.ofReal (g x) = ENNReal.ofReal (max (g x) 0) := by
    intro x
    rcases le_total 0 (g x) with hx | hx
    · rw [max_eq_left hx]
    · rw [max_eq_right hx, ENNReal.ofReal_of_nonpos hx, ENNReal.ofReal_zero]
  have hnn : ∀ x, (0 : ℝ) ≤ max (g x) 0 := fun x => le_max_right _ _
  have hmeas : Measurable fun x => max (g x) 0 := hg.max measurable_const
  simp_rw [hpos]
  rw [lintegral_eq_lintegral_meas_lt μ (Filter.Eventually.of_forall hnn) hmeas.aemeasurable,
    lintegral_eq_lintegral_meas_lt ν (Filter.Eventually.of_forall hnn) hmeas.aemeasurable]
  exact lintegral_mono fun t => hle t

omit [MeasurableSpace α] in
/-- The indicator of an upper set is monotone. -/
private theorem monotone_indicator_one_of_isUpperSet [Preorder α] {s : Set α}
    (hs : IsUpperSet s) : Monotone (s.indicator (1 : α → ℝ)) := by
  intro a b hab
  by_cases ha : a ∈ s
  · rw [indicator_of_mem ha, indicator_of_mem (hs hab ha)]
    exact le_rfl
  · rw [indicator_of_notMem ha]
    exact indicator_apply_nonneg fun _ => zero_le_one

namespace StochasticLE

variable [Preorder α] {μ ν ρ : Measure α}

/-- Every measure is stochastically below itself. -/
@[refl]
theorem refl (μ : Measure α) : StochasticLE μ μ :=
  fun _ _ _ => le_rfl

/-- Stochastic dominance is transitive. -/
@[trans]
theorem trans (hμν : StochasticLE μ ν) (hνρ : StochasticLE ν ρ) : StochasticLE μ ρ :=
  fun _ hs hup => (hμν hs hup).trans (hνρ hs hup)

/-- For probability measures, stochastic dominance reverses on measurable lower sets: if `μ` is
stochastically below `ν`, then every measurable lower set has at least as much mass under `μ`. -/
theorem measure_le_of_isLowerSet [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : StochasticLE μ ν) {s : Set α} (hs : MeasurableSet s) (hlow : IsLowerSet s) :
    ν s ≤ μ s := by
  have hcompl : μ sᶜ ≤ ν sᶜ := h hs.compl hlow.compl
  have hμ : μ s + μ sᶜ = 1 := by rw [measure_add_measure_compl hs, measure_univ]
  have hν : ν s + ν sᶜ = 1 := by rw [measure_add_measure_compl hs, measure_univ]
  refine ENNReal.le_of_add_le_add_right (measure_ne_top ν sᶜ) ?_
  calc ν s + ν sᶜ = μ s + μ sᶜ := by rw [hμ, hν]
    _ ≤ μ s + ν sᶜ := by gcongr

/-- If `μ` is stochastically below `ν`, then the positive part of every measurable monotone
function has a weakly larger Lebesgue integral under `ν`. No integrability or normalization is
needed. -/
theorem lintegral_ofReal_le (h : StochasticLE μ ν) {f : α → ℝ} (hf : Measurable f)
    (hmono : Monotone f) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂ν := by
  refine lintegral_ofReal_le_of_forall_measure_le hf fun t => ?_
  refine h (measurableSet_lt measurable_const (hf.max measurable_const)) ?_
  intro a b hab ha
  exact lt_of_lt_of_le ha (max_le_max (hmono hab) le_rfl)

/-- If `μ` is stochastically below `ν` as probability measures, then the negative part of every
measurable monotone function has a weakly larger Lebesgue integral under `μ`. -/
theorem lintegral_ofReal_neg_le [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : StochasticLE μ ν) {f : α → ℝ} (hf : Measurable f) (hmono : Monotone f) :
    ∫⁻ x, ENNReal.ofReal (-f x) ∂ν ≤ ∫⁻ x, ENNReal.ofReal (-f x) ∂μ := by
  refine lintegral_ofReal_le_of_forall_measure_le hf.neg fun t => ?_
  refine h.measure_le_of_isLowerSet
    (measurableSet_lt measurable_const (hf.neg.max measurable_const)) ?_
  intro a b hba ha
  exact lt_of_lt_of_le ha (max_le_max (neg_le_neg (hmono hba)) le_rfl)

/-- **Expected-utility comparison for first-order stochastic dominance.** If `μ` is stochastically
below `ν` as probability measures, then every measurable monotone function that is integrable
under both measures has a weakly larger expectation under `ν`. -/
theorem integral_le [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : StochasticLE μ ν) {f : α → ℝ} (hf : Measurable f) (hmono : Monotone f)
    (hfμ : Integrable f μ) (hfν : Integrable f ν) :
    ∫ x, f x ∂μ ≤ ∫ x, f x ∂ν := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hfμ,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hfν]
  refine sub_le_sub ?_ ?_
  · exact ENNReal.toReal_mono hfν.lintegral_lt_top.ne (h.lintegral_ofReal_le hf hmono)
  · exact ENNReal.toReal_mono hfμ.neg.lintegral_lt_top.ne (h.lintegral_ofReal_neg_le hf hmono)

/-- If every bounded measurable monotone function has a weakly larger expectation under `ν` than
under `μ`, then `μ` is stochastically below `ν`. The proof tests indicators of measurable upper
sets. -/
theorem of_forall_integral_le [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : α → ℝ, Measurable f → Monotone f → (∃ C, ∀ x, |f x| ≤ C) →
      ∫ x, f x ∂μ ≤ ∫ x, f x ∂ν) :
    StochasticLE μ ν := by
  intro s hs hup
  have hbound : ∀ x, |s.indicator (1 : α → ℝ) x| ≤ 1 := by
    intro x
    by_cases hx : x ∈ s <;> simp [hx]
  have hint := h (s.indicator 1) (measurable_const.indicator hs)
    (monotone_indicator_one_of_isUpperSet hup) ⟨1, hbound⟩
  rw [integral_indicator_one hs, integral_indicator_one hs, measureReal_def,
    measureReal_def] at hint
  exact (ENNReal.toReal_le_toReal (measure_ne_top μ s) (measure_ne_top ν s)).1 hint

/-- **Expected-utility characterization of first-order stochastic dominance.** For probability
measures, `μ` is stochastically below `ν` if and only if every bounded measurable monotone
function has a weakly larger expectation under `ν`. -/
theorem iff_forall_integral_le [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    StochasticLE μ ν ↔ ∀ f : α → ℝ, Measurable f → Monotone f → (∃ C, ∀ x, |f x| ≤ C) →
      ∫ x, f x ∂μ ≤ ∫ x, f x ∂ν := by
  refine ⟨fun h f hf hmono hC => ?_, of_forall_integral_le⟩
  obtain ⟨C, hC⟩ := hC
  have hbound : ∀ ρ : Measure α, ∀ᵐ x ∂ρ, ‖f x‖ ≤ C := fun ρ =>
    Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact hC x
  exact h.integral_le hf hmono (Integrable.of_bound hf.aestronglyMeasurable C (hbound μ))
    (Integrable.of_bound hf.aestronglyMeasurable C (hbound ν))

/-- Stochastic dominance is preserved by measurable monotone maps: if `μ` is stochastically below
`ν`, then so are their pushforwards along `g`. -/
theorem map {β : Type*} [MeasurableSpace β] [Preorder β] (h : StochasticLE μ ν) {g : α → β}
    (hg : Measurable g) (hmono : Monotone g) :
    StochasticLE (μ.map g) (ν.map g) := by
  intro s hs hup
  rw [Measure.map_apply hg hs, Measure.map_apply hg hs]
  exact h (hg hs) (hup.preimage hmono)

end StochasticLE

end MathEconLib
