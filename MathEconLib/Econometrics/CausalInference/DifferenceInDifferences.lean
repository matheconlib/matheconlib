/-
Copyright (c) 2027 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

public import MathEconLib.Econometrics.CausalInference.MeanEffect
public import MathEconLib.Statistics.TwoWayContrast
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.Abel

/-!
# Difference in differences for arbitrary measures

The outcome at each date `s` is a potential response `Y s`. A unit's regime `G i` is its whole
treatment path, for example an adoption date or a dose, and `H i` is the path it is compared with.
Usually `H` is constant at the untreated path, and the response it selects is the untreated outcome.
It may also vary across units, for example when a policy changes each unit's dose.

Groups are measures on the space of units. Nothing is assumed about the number of units, about
positive-probability cells, or about the comparison group being untreated. The identities hold for
any measures. Their integrals are group means when the measures are probability measures and `E` is
complete, and this is how parallel trends and average effects are to be read. For two groups in one
population, `did_cond_eq_att` states the comparison of conditional means, and there both groups must
have positive mass.

**Panel data.** Both dates are observed for the same units, and the changes are averaged. The
difference in differences equals the gap in reference changes plus the gap in changes of effects
(`did_eq`). This is the contrast of two groups in `MeanEffect`, applied to the schedule of changes.
Only these two changes need to be integrable. Outcome levels may have no mean, and neither may the
effects at a single date.

**Repeated cross-sections.** Different units are observed at each date, so each group has one law
per date, and levels are averaged. The same identity holds (`did_crossSection_eq`). If units are
sampled at dates independent of their characteristics, each date's law gives the same distribution
of characteristics as the group itself (`map_cond_inter_of_indepFun`).

**Many groups and dates.** Any two-way contrast of observed means is the same contrast of effects
under parallel trends (`sum_smul_integral_change_eq`, `sum_smul_integral_change_eq_effect`,
`sum_smul_integral_eq`).

**Estimated counterfactual changes.** Regression adjustment, weighting, doubly robust adjustment,
and synthetic controls replace the comparison group by some value `c`. If the target group has no
mean effect at baseline, their error is the difference between the mean reference change of the
target group and `c` (`integral_change_sub_eq`).

## References

* Brantly Callaway and Pedro H. C. Sant'Anna (2021), *Difference-in-Differences with multiple time
  periods*, Journal of Econometrics **225**(2), 200–230.
  [DOI: 10.1016/j.jeconom.2020.12.001](https://doi.org/10.1016/j.jeconom.2020.12.001).
* Pedro H. C. Sant'Anna and Jun Zhao (2020), *Doubly robust difference-in-differences estimators*,
  Journal of Econometrics **219**(1), 101–122, for panel data and repeated cross-sections.
  [DOI: 10.1016/j.jeconom.2020.06.003](https://doi.org/10.1016/j.jeconom.2020.06.003).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MathEconLib.Statistics

namespace MathEconLib.CausalInference.DifferenceInDifferences

variable {Ω R T E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Y : T → PotentialResponse R Ω E} {G H : Ω → R} {obs : T → Ω → E} {b t : T} {ν κ : Measure Ω}

/-! ### Panel data -/

omit [NormedSpace ℝ E] in
private theorem consistent_change (consistent_base : obs b =ᵐ[ν] (Y b).select G)
    (consistent_post : obs t =ᵐ[ν] (Y t).select G) :
    (fun i ↦ obs t i - obs b i) =ᵐ[ν] PotentialResponse.select (Y t - Y b) G :=
  consistent_post.sub consistent_base

/-- In any group, the observed change is the reference change plus the change in the effect. This is
`PotentialResponse.integral_eq` for the schedule of changes, so neither the outcomes nor the effects
need to be integrable at a single date. -/
theorem integral_change_eq (consistent_base : obs b =ᵐ[ν] (Y b).select G)
    (consistent_post : obs t =ᵐ[ν] (Y t).select G)
    (reference : Integrable (fun i ↦ (Y t).select H i - (Y b).select H i) ν)
    (effect : Integrable (fun i ↦ (Y t).effect G H i - (Y b).effect G H i) ν) :
    ∫ i, (obs t i - obs b i) ∂ν = ∫ i, ((Y t).select H i - (Y b).select H i) ∂ν +
      ∫ i, ((Y t).effect G H i - (Y b).effect G H i) ∂ν := by
  simp only [← PotentialResponse.effect_sub] at effect ⊢
  exact PotentialResponse.integral_eq (consistent_change consistent_base consistent_post)
    reference effect

/-- For a target group without a mean effect at baseline, subtracting any value `c` from its
observed change gives its effect at follow-up, up to the error of `c` as its reference change. -/
theorem integral_change_sub_eq (consistent_base : obs b =ᵐ[ν] (Y b).select G)
    (consistent_post : obs t =ᵐ[ν] (Y t).select G)
    (reference : Integrable (fun i ↦ (Y t).select H i - (Y b).select H i) ν)
    (effect_base : Integrable ((Y b).effect G H) ν)
    (effect_post : Integrable ((Y t).effect G H) ν)
    (no_anticipation : ∫ i, (Y b).effect G H i ∂ν = 0) (c : E) :
    ∫ i, (obs t i - obs b i) ∂ν - c = ∫ i, (Y t).effect G H i ∂ν +
      (∫ i, ((Y t).select H i - (Y b).select H i) ∂ν - c) := by
  rw [integral_change_eq consistent_base consistent_post reference (effect_post.sub effect_base),
    integral_sub effect_post effect_base, no_anticipation]
  abel

/-- **Difference in differences, panel data.** For any two measures, the contrast of observed
changes is the contrast of reference changes plus the contrast of changes in effects. Each
hypothesis under `ν + κ` is the hypothesis under both measures. -/
theorem did_eq (consistent_base : obs b =ᵐ[ν + κ] (Y b).select G)
    (consistent_post : obs t =ᵐ[ν + κ] (Y t).select G)
    (reference : Integrable (fun i ↦ (Y t).select H i - (Y b).select H i) (ν + κ))
    (effect : Integrable (fun i ↦ (Y t).effect G H i - (Y b).effect G H i) (ν + κ)) :
    ∫ i, (obs t i - obs b i) ∂ν - ∫ i, (obs t i - obs b i) ∂κ =
      (∫ i, ((Y t).select H i - (Y b).select H i) ∂ν -
        ∫ i, ((Y t).select H i - (Y b).select H i) ∂κ) +
      (∫ i, ((Y t).effect G H i - (Y b).effect G H i) ∂ν -
        ∫ i, ((Y t).effect G H i - (Y b).effect G H i) ∂κ) := by
  simp only [← PotentialResponse.effect_sub] at effect ⊢
  exact PotentialResponse.integral_sub_integral_eq
    (consistent_change consistent_base consistent_post) reference effect

/-- **Identification of the average treatment effect on the treated.** For two probability laws, it
suffices that mean reference changes are equal, that the target group has no mean effect at
baseline, and that the effect in the comparison group does not change on average. The comparison
group may already be treated, and its effects at single dates need not be integrable. -/
theorem did_eq_att (consistent_base : obs b =ᵐ[ν + κ] (Y b).select G)
    (consistent_post : obs t =ᵐ[ν + κ] (Y t).select G)
    (reference : Integrable (fun i ↦ (Y t).select H i - (Y b).select H i) (ν + κ))
    (effect_base : Integrable ((Y b).effect G H) ν)
    (effect_post : Integrable ((Y t).effect G H) ν)
    (effect_comparison : Integrable (fun i ↦ (Y t).effect G H i - (Y b).effect G H i) κ)
    (parallel : ∫ i, ((Y t).select H i - (Y b).select H i) ∂ν =
      ∫ i, ((Y t).select H i - (Y b).select H i) ∂κ)
    (no_anticipation : ∫ i, (Y b).effect G H i ∂ν = 0)
    (comparison : ∫ i, ((Y t).effect G H i - (Y b).effect G H i) ∂κ = 0) :
    ∫ i, (obs t i - obs b i) ∂ν - ∫ i, (obs t i - obs b i) ∂κ =
      ∫ i, (Y t).effect G H i ∂ν := by
  rw [did_eq consistent_base consistent_post reference
    (integrable_add_measure.2 ⟨effect_post.sub effect_base, effect_comparison⟩), parallel,
    comparison, integral_sub effect_post effect_base, no_anticipation]
  simp

/-- **Comparison of two groups in a population.** Here `A` and `B` are two measurable events of
positive mass under a finite measure `μ`, and group means are conditional means. The assumptions are
stated on `μ`, without dividing by the size of a group: untreated outcomes change by `δ` on average
in both groups, the target group has no mean effect at baseline, and the effect in the comparison
group does not change on average.

Positive mass is essential. A null group satisfies every assumption about it, but its conditional
measure is zero, so the contrast would leave out the common change `δ`.

Measurability of the events and completeness of `E` matter for the interpretation, not for the
proof, so they are not hypotheses. Conditioning on a set that is not measurable is conditioning on a
measurable set that contains it, and integrals are means when `E` is complete, for example
finite-dimensional. -/
theorem did_cond_eq_att {μ : Measure Ω} [IsFiniteMeasure μ] {A B : Set Ω} (pos_target : μ A ≠ 0)
    (pos_comparison : μ B ≠ 0) (consistent_base : obs b =ᵐ[μ.restrict (A ∪ B)] (Y b).select G)
    (consistent_post : obs t =ᵐ[μ.restrict (A ∪ B)] (Y t).select G)
    (reference : IntegrableOn (fun i ↦ (Y t).select H i - (Y b).select H i) (A ∪ B) μ)
    (effect_base : IntegrableOn ((Y b).effect G H) A μ)
    (effect_post : IntegrableOn ((Y t).effect G H) A μ)
    (effect_comparison : IntegrableOn (fun i ↦ (Y t).effect G H i - (Y b).effect G H i) B μ)
    {δ : E} (trend_target : ∫ i in A, ((Y t).select H i - (Y b).select H i) ∂μ = μ.real A • δ)
    (trend_comparison : ∫ i in B, ((Y t).select H i - (Y b).select H i) ∂μ = μ.real B • δ)
    (no_anticipation : ∫ i in A, (Y b).effect G H i ∂μ = 0)
    (comparison : ∫ i in B, ((Y t).effect G H i - (Y b).effect G H i) ∂μ = 0) :
    ∫ i, (obs t i - obs b i) ∂μ[|A] - ∫ i, (obs t i - obs b i) ∂μ[|B] =
      ∫ i, (Y t).effect G H i ∂μ[|A] := by
  have hcond (S : Set Ω) (f : Ω → E) : ∫ i, f i ∂μ[|S] = (μ.real S)⁻¹ • ∫ i in S, f i ∂μ := by
    rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, Measure.real]
  have hmean {S : Set Ω} (hS : μ S ≠ 0)
      (h : ∫ i in S, ((Y t).select H i - (Y b).select H i) ∂μ = μ.real S • δ) :
      ∫ i, ((Y t).select H i - (Y b).select H i) ∂μ[|S] = δ := by
    rw [hcond, h, inv_smul_smul₀ ((measureReal_ne_zero_iff (measure_ne_top _ _)).2 hS)]
  have hae {p : Ω → Prop} (h : ∀ᵐ i ∂μ.restrict (A ∪ B), p i) : ∀ᵐ i ∂(μ[|A] + μ[|B]), p i :=
    ae_add_measure_iff.2
      ⟨Measure.ae_smul_measure (ae_restrict_of_ae_restrict_of_subset Set.subset_union_left h) _,
        Measure.ae_smul_measure (ae_restrict_of_ae_restrict_of_subset Set.subset_union_right h) _⟩
  have hint {S : Set Ω} (hS : μ S ≠ 0) {f : Ω → E} (h : IntegrableOn f S μ) :
      Integrable f μ[|S] := Integrable.smul_measure h (ENNReal.inv_ne_top.2 hS)
  refine did_eq_att (hae consistent_base) (hae consistent_post)
    (integrable_add_measure.2 ⟨hint pos_target (reference.mono_set Set.subset_union_left),
      hint pos_comparison (reference.mono_set Set.subset_union_right)⟩)
    (hint pos_target effect_base) (hint pos_target effect_post)
    (hint pos_comparison effect_comparison)
    ((hmean pos_target trend_target).trans (hmean pos_comparison trend_comparison).symm) ?_ ?_
  · rw [hcond, no_anticipation, smul_zero]
  · rw [hcond, comparison, smul_zero]

/-! ### Repeated cross-sections -/

/-- **Difference in differences, repeated cross-sections.** Group measures may differ by date. The
contrast of observed outcomes splits as in panel data, with each date's integral taken under the
measure at that date. -/
theorem did_crossSection_eq {ν κ : T → Measure Ω}
    (consistent_base : obs b =ᵐ[ν b + κ b] (Y b).select G)
    (consistent_post : obs t =ᵐ[ν t + κ t] (Y t).select G)
    (reference_base : Integrable ((Y b).select H) (ν b + κ b))
    (reference_post : Integrable ((Y t).select H) (ν t + κ t))
    (effect_base : Integrable ((Y b).effect G H) (ν b + κ b))
    (effect_post : Integrable ((Y t).effect G H) (ν t + κ t)) :
    (∫ i, obs t i ∂ν t - ∫ i, obs b i ∂ν b) - (∫ i, obs t i ∂κ t - ∫ i, obs b i ∂κ b) =
      ((∫ i, (Y t).select H i ∂ν t - ∫ i, (Y b).select H i ∂ν b) -
        (∫ i, (Y t).select H i ∂κ t - ∫ i, (Y b).select H i ∂κ b)) +
      ((∫ i, (Y t).effect G H i ∂ν t - ∫ i, (Y b).effect G H i ∂ν b) -
        (∫ i, (Y t).effect G H i ∂κ t - ∫ i, (Y b).effect G H i ∂κ b)) := by
  rw [sub_sub_sub_comm, PotentialResponse.integral_sub_integral_eq consistent_post reference_post
    effect_post, PotentialResponse.integral_sub_integral_eq consistent_base reference_base
    effect_base]
  abel

/-- If the sampling date `S` is independent of the characteristics `Z` of a unit, then sampling a
group at some dates leaves the distribution of characteristics in the group unchanged. Here `Z` can
collect covariates, the treatment path, and all potential outcomes. -/
theorem map_cond_inter_of_indepFun {Z S : Type*} [MeasurableSpace Z] [MeasurableSpace S]
    {μ : Measure Ω} [IsFiniteMeasure μ] {z : Ω → Z} {s : Ω → S} (hz : Measurable z)
    (hs : Measurable s) (h : IndepFun z s μ) {A : Set Z} (hA : MeasurableSet A) {B : Set S}
    (hB : MeasurableSet B) (hpos : μ (s ⁻¹' B) ≠ 0) :
    (μ[|z ⁻¹' A ∩ s ⁻¹' B]).map z = (μ[|z ⁻¹' A]).map z := by
  ext C hC
  have hi (D : Set Z) (hD : MeasurableSet D) :
      μ (z ⁻¹' D ∩ s ⁻¹' B) = μ (z ⁻¹' D) * μ (s ⁻¹' B) :=
    h.measure_inter_preimage_eq_mul _ _ hD hB
  rw [Measure.map_apply hz hC, Measure.map_apply hz hC, cond_apply ((hz hA).inter (hs hB)),
    cond_apply (hz hA), Set.inter_right_comm, ← Set.preimage_inter, hi _ hA, hi _ (hA.inter hC),
    ENNReal.mul_inv (.inr (measure_ne_top _ _)) (.inr hpos), mul_mul_mul_comm,
    ENNReal.inv_mul_cancel hpos (measure_ne_top _ _), mul_one]

/-! ### Many groups and dates -/

section Table

variable {J : Type*} [Fintype J] [Fintype T] {a : J → T → ℝ} (ha : IsTwoWayContrast a)

include ha

/-- **Group-by-date tables.** Suppose each weighted observed mean is an untreated mean plus an
effect, and untreated means are additive up to departures `δ` from parallel trends. The contrast of
observed means is the contrast of effects plus the contrast of departures. -/
theorem sum_smul_eq_sum_effect {V : Type*} [AddCommGroup V] [Module ℝ V]
    {obs untreated effect δ : J → T → V} {u : J → V} {v : T → V}
    (decomposition : ∀ j s, a j s ≠ 0 → obs j s = untreated j s + effect j s)
    (trend : ∀ j s, a j s ≠ 0 → untreated j s = u j + v s + δ j s) :
    ∑ j, ∑ s, a j s • obs j s =
      ∑ j, ∑ s, a j s • effect j s + ∑ j, ∑ s, a j s • δ j s := by
  rw [ha.sum_smul_congr (m' := fun j s ↦ effect j s + δ j s) u v fun j s h ↦ by
    rw [decomposition j s h, trend j s h]; abel]
  simp only [smul_add, Finset.sum_add_distrib]

/-- **Panel data, many groups and dates.** A two-way contrast of observed changes since a common
baseline `b` is the same contrast of changes in effects, up to the contrast of any departure `δ`
from parallel trends. Beyond the baseline, cells with zero weight are unrestricted. -/
theorem sum_smul_integral_change_eq {ν : J → Measure Ω}
    (consistent_base : ∀ j, obs b =ᵐ[ν j] (Y b).select G)
    (consistent : ∀ j s, a j s ≠ 0 → obs s =ᵐ[ν j] (Y s).select G)
    (reference : ∀ j s, a j s ≠ 0 →
      Integrable (fun i ↦ (Y s).select H i - (Y b).select H i) (ν j))
    (effect : ∀ j s, a j s ≠ 0 → Integrable (fun i ↦ (Y s).effect G H i - (Y b).effect G H i) (ν j))
    {u : J → E} {v : T → E} {δ : J → T → E}
    (trend : ∀ j s, a j s ≠ 0 →
      ∫ i, ((Y s).select H i - (Y b).select H i) ∂ν j = u j + v s + δ j s) :
    ∑ j, ∑ s, a j s • ∫ i, (obs s i - obs b i) ∂ν j =
      ∑ j, ∑ s, a j s • ∫ i, ((Y s).effect G H i - (Y b).effect G H i) ∂ν j +
        ∑ j, ∑ s, a j s • δ j s :=
  sum_smul_eq_sum_effect ha (fun j s h ↦ integral_change_eq (consistent_base j) (consistent j s h)
    (reference j s h) (effect j s h)) trend

/-- With integrable effects, those at the baseline drop out of
`sum_smul_integral_change_eq`, because the weights of each group sum to zero. -/
theorem sum_smul_integral_change_eq_effect {ν : J → Measure Ω}
    (consistent_base : ∀ j, obs b =ᵐ[ν j] (Y b).select G)
    (effect_base : ∀ j, Integrable ((Y b).effect G H) (ν j))
    (consistent : ∀ j s, a j s ≠ 0 → obs s =ᵐ[ν j] (Y s).select G)
    (reference : ∀ j s, a j s ≠ 0 →
      Integrable (fun i ↦ (Y s).select H i - (Y b).select H i) (ν j))
    (effect : ∀ j s, a j s ≠ 0 → Integrable ((Y s).effect G H) (ν j))
    {u : J → E} {v : T → E} {δ : J → T → E}
    (trend : ∀ j s, a j s ≠ 0 →
      ∫ i, ((Y s).select H i - (Y b).select H i) ∂ν j = u j + v s + δ j s) :
    ∑ j, ∑ s, a j s • ∫ i, (obs s i - obs b i) ∂ν j =
      ∑ j, ∑ s, a j s • ∫ i, (Y s).effect G H i ∂ν j + ∑ j, ∑ s, a j s • δ j s := by
  rw [sum_smul_integral_change_eq ha consistent_base consistent reference
    (fun j s h ↦ (effect j s h).sub (effect_base j)) trend]
  refine congrArg (· + _) (ha.sum_smul_congr (fun j ↦ -∫ i, (Y b).effect G H i ∂ν j) 0
    fun j s h ↦ ?_)
  rw [integral_sub (effect j s h) (effect_base j), Pi.zero_apply]
  abel

/-- **Repeated cross-sections, many groups and dates.** A two-way contrast of observed outcomes,
each integrated under the measure of its own group and date, is that of effects, up to the contrast
of any departure `δ` from parallel trends. Cells with zero weight are unrestricted. -/
theorem sum_smul_integral_eq {ν : J → T → Measure Ω}
    (consistent : ∀ j s, a j s ≠ 0 → obs s =ᵐ[ν j s] (Y s).select G)
    (reference : ∀ j s, a j s ≠ 0 → Integrable ((Y s).select H) (ν j s))
    (effect : ∀ j s, a j s ≠ 0 → Integrable ((Y s).effect G H) (ν j s))
    {u : J → E} {v : T → E} {δ : J → T → E}
    (trend : ∀ j s, a j s ≠ 0 → ∫ i, (Y s).select H i ∂ν j s = u j + v s + δ j s) :
    ∑ j, ∑ s, a j s • ∫ i, obs s i ∂ν j s =
      ∑ j, ∑ s, a j s • ∫ i, (Y s).effect G H i ∂ν j s + ∑ j, ∑ s, a j s • δ j s :=
  sum_smul_eq_sum_effect ha (fun j s h ↦ PotentialResponse.integral_eq (consistent j s h)
    (reference j s h) (effect j s h)) trend

end Table

end MathEconLib.CausalInference.DifferenceInDifferences
