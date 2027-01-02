/-
Copyright (c) 2026 Jingyuan Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingyuan Li
-/
module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Probability.CDF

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
sets, so the comparison reverses for the negative part. Conversely, for finite measures, testing
indicators of measurable upper sets recovers the order from expected-utility comparisons for
bounded utilities.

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
* `MathEconLib.StochasticLE.of_forall_integral_le`: conversely, for finite measures, larger
  expectations for every bounded measurable monotone function imply stochastic dominance.
* `MathEconLib.stochasticLE_iff_forall_integral_le`: for probability measures, stochastic
  dominance is equivalent to larger expectations for every bounded measurable monotone function.
* `MathEconLib.StochasticLE.map`, `MathEconLib.StochasticLE.add`, `MathEconLib.StochasticLE.smul`:
  stochastic dominance is preserved by measurable monotone maps, sums, and scaling.
* `MathEconLib.StochasticLE.dirac_of_le`: point masses are ordered by their locations.

### The real line

* `MathEconLib.StochasticLE.measure_Ioi_le`, `MathEconLib.StochasticLE.measure_Ici_le`: open and
  closed upper tails have larger mass under the dominating measure.
* `MathEconLib.stochasticLE_iff_forall_measure_Ioi_le`: comparison of open upper tails.
* `MathEconLib.stochasticLE_iff_forall_cdf_le`: the CDF of the larger measure lies below.
* `MathEconLib.StochasticLE.antisymm`: antisymmetry for probability measures on `ℝ`.
* `MathEconLib.stochasticLE_iff_forall_integral_le_of_real`: expected-utility comparison for every
  bounded monotone utility on `ℝ`, with no separate measurability hypothesis.
* `MathEconLib.stochasticLE_dirac_iff`: `δ x` is below `δ y` exactly when `x ≤ y`.

### Finite linear orders

* `MathEconLib.stochasticLE_iff_forall_measure_Iic_le_of_finite`: for probability measures on a
  finite linear order, comparison of closed lower rays, `ν (Iic a) ≤ μ (Iic a)`.

### Finite-dimensional orthants

* `MathEconLib.upperRightOrthant`: the strict upper-right orthant of a corner in
  `Fin n → ℝ`.
* `MathEconLib.StochasticLE.measure_upperRightOrthant_le`: stochastic dominance implies
  comparison of upper-right orthant probabilities. The converse is false for `n ≥ 2`;
  see the counterexample in `MathEconLibTest/ForMathlib/MeasureTheory/StochasticDominance.lean`.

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
  have hpos : ∀ x, ENNReal.ofReal (g x) = ENNReal.ofReal (max (g x) 0) := fun x => by
    simp [ENNReal.ofReal_max]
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
private theorem lintegral_ofReal_neg_le [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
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

/-- For finite measures, if every bounded measurable monotone function has a weakly larger
expectation under `ν` than under `μ`, then `μ` is stochastically below `ν`. The proof tests
indicators of measurable upper sets. Finiteness is what lets the real-valued indicator integrals
`μ.real s ≤ ν.real s` recover the inequality `μ s ≤ ν s` of set masses. -/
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
theorem _root_.MathEconLib.stochasticLE_iff_forall_integral_le
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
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

/-- Stochastic dominance is preserved by adding measures. -/
theorem add {μ₁ μ₂ ν₁ ν₂ : Measure α} (h₁ : StochasticLE μ₁ ν₁) (h₂ : StochasticLE μ₂ ν₂) :
    StochasticLE (μ₁ + μ₂) (ν₁ + ν₂) := by
  intro s hs hup
  rw [add_apply, add_apply]
  exact add_le_add (h₁ hs hup) (h₂ hs hup)

/-- Stochastic dominance is preserved by scaling both measures by the same constant. -/
theorem smul (h : StochasticLE μ ν) (c : ℝ≥0∞) : StochasticLE (c • μ) (c • ν) := by
  intro s hs hup
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul' le_rfl (h hs hup)

/-- A point mass is stochastically below a point mass at a weakly larger outcome. -/
theorem dirac_of_le {x y : α} (hxy : x ≤ y) :
    StochasticLE (Measure.dirac x) (Measure.dirac y) := by
  intro s hs hup
  rw [Measure.dirac_apply' x hs, Measure.dirac_apply' y hs]
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx, indicator_of_mem (hup hxy hx)]
    exact le_rfl
  · rw [indicator_of_notMem hx]
    exact zero_le

end StochasticLE

/-! ### The real line -/

section Real

open ProbabilityTheory Filter Topology

/-- Open upper tails have weakly larger mass under the dominating measure. -/
theorem StochasticLE.measure_Ioi_le {μ ν : Measure ℝ} (h : StochasticLE μ ν) (t : ℝ) :
    μ (Ioi t) ≤ ν (Ioi t) :=
  h measurableSet_Ioi (IsUpperSet.Ioi t)

/-- Closed upper tails have weakly larger mass under the dominating measure. -/
theorem StochasticLE.measure_Ici_le {μ ν : Measure ℝ} (h : StochasticLE μ ν) (t : ℝ) :
    μ (Ici t) ≤ ν (Ici t) :=
  h measurableSet_Ici (IsUpperSet.Ici t)

/-- If every open upper ray has at least as much mass under `ν` as under `μ`, then so does the
whole line. -/
private theorem measure_univ_le_of_forall_measure_Ioi_le {μ ν : Measure ℝ}
    (h : ∀ t, μ (Ioi t) ≤ ν (Ioi t)) : μ univ ≤ ν univ := by
  have hmono : Monotone fun n : ℕ => Ioi (-(n : ℝ)) := fun m n hmn =>
    Ioi_subset_Ioi (neg_le_neg (Nat.cast_le.2 hmn))
  have hunion : ⋃ n : ℕ, Ioi (-(n : ℝ)) = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (-x)
    exact ⟨n, by rw [mem_Ioi]; linarith⟩
  have hμ := tendsto_measure_iUnion_atTop (μ := μ) hmono
  have hν := tendsto_measure_iUnion_atTop (μ := ν) hmono
  rw [hunion] at hμ hν
  exact le_of_tendsto_of_tendsto' hμ hν fun n => h _

/-- If every open upper ray has at least as much mass under the finite measure `ν` as under `μ`,
then so does every closed upper ray. This uses continuity of `ν` from above along
`Ioi (a - 1 / (n + 1))`. -/
private theorem measure_Ici_le_of_forall_measure_Ioi_le {μ ν : Measure ℝ} [IsFiniteMeasure ν]
    (h : ∀ t, μ (Ioi t) ≤ ν (Ioi t)) (a : ℝ) : μ (Ici a) ≤ ν (Ici a) := by
  have hanti : Antitone fun n : ℕ => Ioi (a - 1 / ((n : ℝ) + 1)) := by
    intro m n hmn
    refine Ioi_subset_Ioi ?_
    have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hmn
    have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hmn'
    linarith
  have hinter : ⋂ n : ℕ, Ioi (a - 1 / ((n : ℝ) + 1)) = Ici a := by
    ext x
    simp only [mem_iInter, mem_Ioi, mem_Ici]
    constructor
    · intro hx
      by_contra hxa
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (not_le.1 hxa))
      linarith [hx n]
    · intro hx n
      have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  have hν := tendsto_measure_iInter_atTop (μ := ν)
    (fun _ => measurableSet_Ioi.nullMeasurableSet) hanti ⟨0, measure_ne_top ν _⟩
  rw [hinter] at hν
  refine ge_of_tendsto' hν fun n => ?_
  have hsub : Ici a ⊆ Ioi (a - 1 / ((n : ℝ) + 1)) := by
    rw [← hinter]
    exact iInter_subset (fun n : ℕ => Ioi (a - 1 / ((n : ℝ) + 1))) n
  exact (measure_mono hsub).trans (h _)

/-- **Upper-tail characterization on the real line.** A measure `μ` on `ℝ` is stochastically below
a finite measure `ν` if and only if `μ (Ioi t) ≤ ν (Ioi t)` for every `t`. Every nonempty upper set
of `ℝ` is the whole line, an open upper ray, or a closed upper ray. -/
theorem stochasticLE_iff_forall_measure_Ioi_le {μ ν : Measure ℝ} [IsFiniteMeasure ν] :
    StochasticLE μ ν ↔ ∀ t, μ (Ioi t) ≤ ν (Ioi t) := by
  refine ⟨fun h t => h.measure_Ioi_le t, fun h s _ hup => ?_⟩
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  by_cases hbdd : BddBelow s
  · have hsub : s ⊆ Ici (sInf s) := fun x hx => csInf_le hbdd hx
    by_cases hmem : sInf s ∈ s
    · rw [hsub.antisymm (hup.Ici_subset hmem)]
      exact measure_Ici_le_of_forall_measure_Ioi_le h _
    · have hs_eq : s = Ioi (sInf s) := by
        refine Subset.antisymm (fun x hx => ?_) (fun x hx => ?_)
        · refine lt_of_le_of_ne (mem_Ici.1 (hsub hx)) ?_
          rintro rfl
          exact hmem hx
        · obtain ⟨y, hy, hyx⟩ := exists_lt_of_csInf_lt hne (mem_Ioi.1 hx)
          exact hup hyx.le hy
      rw [hs_eq]
      exact h _
  · have hs_eq : s = univ := by
      refine eq_univ_of_forall fun x => ?_
      obtain ⟨y, hy, hyx⟩ := not_bddBelow_iff.1 hbdd x
      exact hup hyx.le hy
    rw [hs_eq]
    exact measure_univ_le_of_forall_measure_Ioi_le h

/-- **CDF characterization on the real line.** For probability measures on `ℝ`, `μ` is
stochastically below `ν` if and only if the CDF of `ν` lies weakly below the CDF of `μ`. -/
theorem stochasticLE_iff_forall_cdf_le {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    StochasticLE μ ν ↔ ∀ t, cdf ν t ≤ cdf μ t := by
  have hcdf : ∀ t, cdf ν t ≤ cdf μ t ↔ ν (Iic t) ≤ μ (Iic t) := fun t => by
    rw [← ofReal_cdf ν, ← ofReal_cdf μ, ENNReal.ofReal_le_ofReal_iff (cdf_nonneg μ t)]
  refine ⟨fun h t => (hcdf t).2 (h.measure_le_of_isLowerSet measurableSet_Iic (IsLowerSet.Iic t)),
    fun h => stochasticLE_iff_forall_measure_Ioi_le.2 fun t => ?_⟩
  rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic,
    prob_compl_eq_one_sub measurableSet_Iic]
  exact tsub_le_tsub_left ((hcdf t).1 (h t)) 1

/-- Stochastic dominance is antisymmetric on probability measures on `ℝ`. -/
theorem StochasticLE.antisymm {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμν : StochasticLE μ ν) (hνμ : StochasticLE ν μ) : μ = ν := by
  refine Measure.eq_of_cdf μ ν ?_
  ext t
  refine le_antisymm ?_ ?_
  · exact stochasticLE_iff_forall_cdf_le.1 hνμ t
  · exact stochasticLE_iff_forall_cdf_le.1 hμν t

/-- **Expected-utility characterization on the real line.** For probability measures on `ℝ`, `μ`
is stochastically below `ν` if and only if every bounded monotone utility has a weakly larger
expectation under `ν`. Monotone functions on `ℝ` are measurable, so no measurability hypothesis is
needed. -/
theorem stochasticLE_iff_forall_integral_le_of_real {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    StochasticLE μ ν ↔ ∀ u : ℝ → ℝ, Monotone u → (∃ C, ∀ x, |u x| ≤ C) →
      ∫ x, u x ∂μ ≤ ∫ x, u x ∂ν := by
  rw [stochasticLE_iff_forall_integral_le]
  exact ⟨fun h u hu hC => h u hu.measurable hu hC, fun h u _ hu hC => h u hu hC⟩

/-- Point masses on `ℝ` are stochastically ordered exactly as their locations. -/
theorem stochasticLE_dirac_iff {x y : ℝ} :
    StochasticLE (Measure.dirac x) (Measure.dirac y) ↔ x ≤ y := by
  refine ⟨fun h => ?_, StochasticLE.dirac_of_le⟩
  by_contra hxy
  have hy : y ∉ Ici x := fun hy => hxy (mem_Ici.1 hy)
  have hle := h.measure_Ici_le x
  rw [Measure.dirac_apply_of_mem (mem_Ici.2 le_rfl), Measure.dirac_apply' y measurableSet_Ici,
    indicator_of_notMem hy] at hle
  simp at hle

end Real

/-! ### Finite linear orders -/

section FiniteLinearOrder

variable {β : Type*} [MeasurableSpace β] [LinearOrder β] [Finite β] [MeasurableSingletonClass β]

omit [MeasurableSpace β] [MeasurableSingletonClass β] in
/-- In a finite linear order, a nonempty lower set is the closed lower ray of its greatest
element. -/
private theorem exists_eq_Iic_of_isLowerSet {s : Set β} (hs : IsLowerSet s) (hne : s.Nonempty) :
    ∃ a, s = Iic a := by
  obtain ⟨a, ha, hmax⟩ := s.exists_max_image id s.toFinite hne
  exact ⟨a, Subset.antisymm (fun b hb => hmax b hb) (fun b hb => hs hb ha)⟩

/-- **CDF characterization on a finite linear order.** For probability measures on a finite linear
order with measurable singletons, `μ` is stochastically below `ν` if and only if every closed lower
ray has weakly more mass under `μ` than under `ν`. -/
theorem stochasticLE_iff_forall_measure_Iic_le_of_finite {μ ν : Measure β}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    StochasticLE μ ν ↔ ∀ a, ν (Iic a) ≤ μ (Iic a) := by
  refine ⟨fun h a => h.measure_le_of_isLowerSet (Iic a).toFinite.measurableSet
    (IsLowerSet.Iic a), fun h s hs hup => ?_⟩
  rcases sᶜ.eq_empty_or_nonempty with hc | hc
  · rw [compl_empty_iff.1 hc, measure_univ, measure_univ]
  obtain ⟨a, ha⟩ := exists_eq_Iic_of_isLowerSet hup.compl hc
  have hcompl : ν sᶜ ≤ μ sᶜ := by
    rw [ha]
    exact h a
  rw [← compl_compl s, prob_compl_eq_one_sub hs.compl, prob_compl_eq_one_sub hs.compl]
  exact tsub_le_tsub_left hcompl 1

end FiniteLinearOrder

/-! ### Finite-dimensional upper-right orthants -/

section FiniteDimensionalOrthants

variable {n : ℕ}

/-- The strict upper-right orthant with corner `a` in `Fin n → ℝ`. -/
def upperRightOrthant (a : Fin n → ℝ) : Set (Fin n → ℝ) := {x | ∀ i, a i < x i}

private lemma measurable_upperRightOrthant (a : Fin n → ℝ) :
    MeasurableSet (upperRightOrthant a) := by
  have h (i : Fin n) : MeasurableSet {x : Fin n → ℝ | a i < x i} :=
    measurableSet_lt measurable_const (measurable_pi_apply i)
  have heq : upperRightOrthant a = ⋂ i, {x : Fin n → ℝ | a i < x i} := by
    ext x
    simp [upperRightOrthant]
  rw [heq]
  exact MeasurableSet.iInter h

private lemma isUpperSet_upperRightOrthant (a : Fin n → ℝ) :
    IsUpperSet (upperRightOrthant a) := by
  intro x y hxy hx i
  exact (hx i).trans_le (hxy i)

namespace StochasticLE

variable {μ ν : Measure (Fin n → ℝ)}

/-- Stochastic dominance compares strict upper-right orthant probabilities in the same
direction. The converse is false for `n ≥ 2`. -/
theorem measure_upperRightOrthant_le (h : StochasticLE μ ν) (a : Fin n → ℝ) :
    μ (upperRightOrthant a) ≤ ν (upperRightOrthant a) :=
  h (measurable_upperRightOrthant a) (isUpperSet_upperRightOrthant a)

end StochasticLE

end FiniteDimensionalOrthants

end MathEconLib
