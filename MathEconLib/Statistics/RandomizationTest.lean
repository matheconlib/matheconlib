/-
Copyright (c) 2026 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Tail p-values and randomization tests

The upper tail p-value of a statistic `T` at the data `x` is the probability of a value at least
as large as `T x`. It is at most `α` with probability at most `α`, whatever the law and the
statistic. Ties and discrete laws are allowed.

Randomization tests apply this along the orbits of a finite group. If the group preserves the law
of the data, the share of group elements that give a statistic at least as large as the observed
one is a valid p-value. The null hypothesis contains every invariant law, so it is composite and
nonparametric, and the result holds in finite samples.

If the law is only close to an invariant one, in the sense that no event is more likely by more than
`δ`, the bound becomes `α + δ`. The average of the law over the group is always invariant, so it can
serve as the comparison.

The statistic in `measure_tail_le` need not be measurable. If the rejection event is not
measurable, the bound is on its outer probability. The randomization tests do need a measurable
statistic: without it, invariance of the law under the group is not enough.

## Main statements

* `measure_tail_le`: Tail p-values are valid for any measure and any real statistic.
* `measure_card_orbit_tail_le`: Randomization p-values are valid under every invariant law.
* `measure_card_orbit_tail_comp_le`: The same after transforming the data, for example by
  recentering them at a candidate parameter. This is the form used to invert the test.
* `measure_card_orbit_tail_le_add`: The bound `α + δ` for a law within `δ` of an invariant law.
* `measure_card_orbit_tail_le_add_of_average`: The same for a law within `δ` of its average over the
  group.

## References

* E. L. Lehmann and Joseph P. Romano (2022), *Testing Statistical Hypotheses*, 4th ed., Springer,
  Chapter 17 on permutation and randomization tests.
  [DOI: 10.1007/978-3-030-70578-7](https://doi.org/10.1007/978-3-030-70578-7).
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace MathEconLib.Statistics

variable {X Y G : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The upper tail probability of a statistic, evaluated at the data, is at most `α` with
probability at most `α`. The statistic need not be measurable, and the law may have atoms. -/
theorem measure_tail_le (μ : Measure X) (T : X → ℝ) (α : ℝ≥0∞) :
    μ {x | μ {y | T x ≤ T y} ≤ α} ≤ α := by
  set A := {x | μ {y | T x ≤ T y} ≤ α}
  rcases A.eq_empty_or_nonempty with h | hne
  · simp [h]
  let f : X → EReal := fun x ↦ T x
  by_cases hatt : ∃ a ∈ A, f a = sInf (f '' A)
  · obtain ⟨a, ha, hfa⟩ := hatt
    refine (measure_mono fun y hy ↦ ?_).trans ha
    exact EReal.coe_le_coe_iff.mp (hfa.trans_le (sInf_le (mem_image_of_mem f hy)))
  -- Otherwise `A` is an increasing union of the upper tails at points of `A`.
  obtain ⟨u, hu, hlim, hmem⟩ := exists_seq_tendsto_sInf (hne.image f) (OrderBot.bddBelow _)
  have hsub : A ⊆ ⋃ n, {y | u n ≤ f y} := fun y hy ↦ by
    have hlt := (sInf_le (mem_image_of_mem f hy)).lt_of_ne fun h ↦ hatt ⟨y, hy, h.symm⟩
    obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hlt)).exists
    exact mem_iUnion.mpr ⟨n, hn.le⟩
  have hmono : Monotone fun n ↦ {y | u n ≤ f y} := fun m n h y hy ↦ (hu h).trans hy
  refine (measure_mono hsub).trans ?_
  rw [hmono.measure_iUnion]
  refine iSup_le fun n ↦ ?_
  obtain ⟨a, ha, hfa⟩ := hmem n
  refine (measure_mono (t := {y | T a ≤ T y}) fun y hy ↦ ?_).trans ha
  exact EReal.coe_le_coe_iff.mp (hfa.trans_le hy)

variable [Group G] [Finite G] [MulAction G Y] [MeasurableConstSMul G Y]

/-- Randomization tests. If a finite group preserves the law of the data, the share of group
elements whose statistic is at least the observed one is at most `α` with probability at most
`α`. -/
theorem measure_card_orbit_tail_le (μ : Measure Y) [IsProbabilityMeasure μ]
    [SMulInvariantMeasure G Y μ] {T : Y → ℝ} (hT : Measurable T) (α : ℝ≥0∞) :
    μ {y | (Nat.card {g : G // T y ≤ T (g • y)} : ℝ≥0∞) ≤ α * Nat.card G} ≤ α := by
  classical
  cases nonempty_fintype G
  let _ : MeasurableSpace G := ⊤
  have _ : DiscreteMeasurableSpace G := ⟨fun _ ↦ trivial⟩
  let N : Y → ℝ≥0∞ := fun y ↦ ∑ g : G, {y | T y ≤ T (g • y)}.indicator 1 y
  have hN (y : Y) : (Nat.card {g : G // T y ≤ T (g • y)} : ℝ≥0∞) = N y := by
    simp [N, indicator_apply, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hNm : Measurable N := Finset.measurable_sum _ fun g _ ↦
    measurable_one.indicator (measurableSet_le hT (hT.comp (measurable_const_smul g)))
  simp only [hN, Nat.card_eq_fintype_card (α := G)]
  set c := α * Fintype.card G
  set E := {y | N y ≤ c}
  have hE : MeasurableSet E := measurableSet_le hNm measurable_const
  have hcount (s : Set G) : Measure.count s = ∑ g : G, s.indicator (1 : G → ℝ≥0∞) g := by
    rw [← lintegral_indicator_one (MeasurableSet.of_discrete), lintegral_count, tsum_fintype]
  -- On each orbit, apply the tail bound to the counting measure on the group.
  have horb (y : Y) : ∑ g : G, E.indicator (1 : Y → ℝ≥0∞) (g • y) ≤ c := by
    have h := measure_tail_le (Measure.count : Measure G) (fun g ↦ T (g • y)) c
    rw [hcount] at h
    refine (Finset.sum_le_sum fun g _ ↦ ?_).trans h
    refine (indicator_apply _ _ _).trans_le ?_
    split_ifs with hg
    · rw [indicator_of_mem]
      · rfl
      change Measure.count {k : G | T (g • y) ≤ T (k • y)} ≤ c
      rw [hcount]
      refine le_of_eq_of_le ?_ (show N (g • y) ≤ c from hg)
      refine (Equiv.sum_comp (Equiv.mulRight g) _).symm.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
      simp [indicator_apply, mul_smul]
    · exact bot_le
  have hmain : μ E * (Fintype.card G : ℝ≥0∞) ≤ c := by
    calc μ E * (Fintype.card G : ℝ≥0∞) = ∑ g : G, μ ((g • ·) ⁻¹' E) := by
          simp [SMulInvariantMeasure.measure_preimage_smul _ hE, mul_comm]
      _ = ∑ g : G, ∫⁻ y, E.indicator 1 (g • y) ∂μ := by
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          rw [← lintegral_indicator_one (hE.preimage (measurable_const_smul g))]
          rfl
      _ = ∫⁻ y, ∑ g : G, E.indicator 1 (g • y) ∂μ := by
          rw [lintegral_finsetSum]
          exact fun g _ ↦ (measurable_one.indicator hE).comp (measurable_const_smul g)
      _ ≤ ∫⁻ _, c ∂μ := lintegral_mono horb
      _ = c := by simp
  have h0 : (Fintype.card G : ℝ≥0∞) ≠ 0 := by simp
  exact (ENNReal.mul_le_mul_iff_left h0 (by simp)).mp hmain

/-- Randomization tests for transformed data. If a finite group preserves the law of `r x`, the
randomization p-value computed from `r x` is valid. To invert the test, let `r` recenter the data
at a candidate parameter. -/
theorem measure_card_orbit_tail_comp_le (μ : Measure X) [IsProbabilityMeasure μ] {r : X → Y}
    (hr : Measurable r) [SMulInvariantMeasure G Y (μ.map r)] {T : Y → ℝ} (hT : Measurable T)
    (α : ℝ≥0∞) :
    μ {x | (Nat.card {g : G // T (r x) ≤ T (g • r x)} : ℝ≥0∞) ≤ α * Nat.card G} ≤ α :=
  have : IsProbabilityMeasure (μ.map r) :=
    (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).mpr ‹_›
  (Measure.le_map_apply hr.aemeasurable _).trans
    (measure_card_orbit_tail_le (G := G) (μ.map r) hT α)

/-- Randomization tests under approximate invariance. If no event is more likely under the law of
the data than under some invariant law by more than `δ`, the randomization p-value is at most `α`
with probability at most `α + δ`. -/
theorem measure_card_orbit_tail_le_add (μ ν : Measure Y) [IsProbabilityMeasure ν]
    [SMulInvariantMeasure G Y ν] {T : Y → ℝ} (hT : Measurable T) (α : ℝ≥0∞) {δ : ℝ≥0∞}
    (h : ∀ A, MeasurableSet A → μ A ≤ ν A + δ) :
    μ {y | (Nat.card {g : G // T y ≤ T (g • y)} : ℝ≥0∞) ≤ α * Nat.card G} ≤ α + δ := by
  refine (h _ ?_).trans (by gcongr; exact measure_card_orbit_tail_le ν hT α)
  classical
  cases nonempty_fintype G
  have hm : Measurable fun y ↦ ∑ g : G, {y | T y ≤ T (g • y)}.indicator (1 : Y → ℝ≥0∞) y :=
    Finset.measurable_sum _ fun g _ ↦
      measurable_one.indicator (measurableSet_le hT (hT.comp (measurable_const_smul g)))
  convert measurableSet_le hm (measurable_const (a := α * Nat.card G)) using 4 with y
  simp [indicator_apply, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The same bound when the comparison is the average of the law over the group. -/
theorem measure_card_orbit_tail_le_add_of_average {G : Type*} [Group G] [Fintype G] [MulAction G Y]
    [MeasurableConstSMul G Y] (μ : Measure Y) [IsProbabilityMeasure μ] {T : Y → ℝ}
    (hT : Measurable T) (α : ℝ≥0∞) {δ : ℝ≥0∞}
    (h : ∀ A, MeasurableSet A →
      μ A ≤ (Fintype.card G : ℝ≥0∞)⁻¹ * ∑ g : G, μ ((g • ·) ⁻¹' A) + δ) :
    μ {y | (Nat.card {g : G // T y ≤ T (g • y)} : ℝ≥0∞) ≤ α * Nat.card G} ≤ α + δ := by
  let ν : Measure Y := (Fintype.card G : ℝ≥0∞)⁻¹ • ∑ g : G, μ.map (g • ·)
  have hν {A : Set Y} (hA : MeasurableSet A) :
      ν A = (Fintype.card G : ℝ≥0∞)⁻¹ * ∑ g : G, μ ((g • ·) ⁻¹' A) := by
    simp [ν, Measure.map_apply (measurable_const_smul _) hA]
  have : IsProbabilityMeasure ν :=
    ⟨by simp [hν .univ, ENNReal.inv_mul_cancel]⟩
  have : SMulInvariantMeasure G Y ν := ⟨fun k A hA ↦ by
    rw [hν hA, hν (measurable_const_smul k hA)]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft k) _ _ fun g ↦ ?_
    simp [preimage_preimage, mul_smul]⟩
  exact measure_card_orbit_tail_le_add μ ν hT α fun A hA ↦ (h A hA).trans_eq (by rw [hν hA])

end MathEconLib.Statistics
