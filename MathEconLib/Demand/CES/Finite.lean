/-
Copyright (c) 2026 Feng Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Feng Lin
-/
module

public import MathEconLib.Demand.CES.Basic
public import Mathlib.MeasureTheory.Measure.Count

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# CES demand for finitely many goods

Under counting measure, the CES results become statements about finite sums, and the best bundle is
unique.

## Main results

* `maximizers_cesSum_finite`: for `σ > 1`, demand with ordinary sums of real numbers.
* `maximizers_cesAggregator_finite`: demand for every `σ > 0` with `σ ≠ 1`, with the aggregator in
  `ℝ≥0∞`.
* `maximizers_spending_finite`: for `0 < ρ < 1`, spending in proportion to the weights.
* `cesAggregator_count`: the aggregator as a real sum, for a nonempty set of goods with positive
  weights and quantities.

The comparison covers every affordable nonnegative bundle, including those with zero quantities.
-/

@[expose] public section

open MeasureTheory MathEconLib.Choice MathEconLib.Preferences
open scoped ENNReal

namespace MathEconLib.Demand

variable {ι : Type*} [Fintype ι] {σ ρ E : ℝ}

/-- With a nonempty finite set of goods, positive weights, and positive quantities, the aggregator
is the usual formula with real numbers, for every `σ`. -/
theorem cesAggregator_count [MeasurableSpace ι] [MeasurableSingletonClass ι] [Nonempty ι]
    {b q : ι → ℝ} (hb : ∀ i, 0 < b i) (hq : ∀ i, 0 < q i) :
    cesAggregator Measure.count σ b q =
      ENNReal.ofReal ((∑ i, b i ^ (1 / σ) * q i ^ ((σ - 1) / σ)) ^ (σ / (σ - 1))) := by
  have hterm : ∀ i, 0 < b i ^ (1 / σ) * q i ^ ((σ - 1) / σ) := fun i =>
    mul_pos (Real.rpow_pos_of_pos (hb i) _) (Real.rpow_pos_of_pos (hq i) _)
  rw [cesAggregator, lintegral_count, tsum_fintype, ← ENNReal.ofReal_rpow_of_pos
    (Finset.sum_pos (fun i _ => hterm i) Finset.univ_nonempty),
    ENNReal.ofReal_sum_of_nonneg fun i _ => (hterm i).le]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_rpow_of_pos (hb i), ENNReal.ofReal_rpow_of_pos (hq i),
    ENNReal.ofReal_mul (Real.rpow_pos_of_pos (hb i) _).le]

/-- **CES demand for finitely many goods.** Let `σ` be positive and different from one, the budget
nonnegative, prices positive, and the weights nonnegative and not all zero. CES demand is the only
bundle that maximizes the CES aggregator among all nonnegative bundles that cost at most `E`. The
sum in the denominator is the price index to the power `1 - σ`. -/
theorem maximizers_cesAggregator_finite [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {b p : ι → ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≠ 1) (hE : 0 ≤ E) (hb : ∀ i, 0 ≤ b i)
    (hb_pos : ∃ i, 0 < b i) (hp : ∀ i, 0 < p i) :
    maximizers (Preference.ofUtility (cesAggregator Measure.count σ b))
        {q | (∀ i, 0 ≤ q i) ∧ ∑ i, p i * q i ≤ E} =
      {fun i => E * b i * p i ^ (-σ) / ∑ k, b k * p k ^ (1 - σ)} := by
  obtain ⟨j, hj⟩ := hb_pos
  have hM : 0 < ∑ i, b i * p i ^ (1 - σ) :=
    Finset.sum_pos' (fun i _ => mul_nonneg (hb i) (Real.rpow_pos_of_pos (hp i) _).le)
      ⟨j, Finset.mem_univ j, mul_pos hj (Real.rpow_pos_of_pos (hp j) _)⟩
  have key : ∀ q : ι → ℝ, (∀ i, 0 ≤ q i) → _ := fun q hq =>
    mem_maximizers_cesAggregator_iff_ae_eq_cesDemand (μ := (Measure.count : Measure ι)) (q := q)
      hσ0 hσ1 hE hb hp
      Integrable.of_finite (by simpa only [integral_count] using hM) hq
  have hD : cesDemand (Measure.count : Measure ι) σ b p E = fun i =>
      E * b i * p i ^ (-σ) / ∑ k, b k * p k ^ (1 - σ) := by
    funext i; rw [cesDemand_eq hσ1 hp (by rwa [integral_count]), integral_count]
  simp only [hD, integral_count, Filter.EventuallyEq, Measure.ae_count_iff, ← funext_iff,
    Integrable.of_finite, true_and] at key
  ext q
  rw [Set.mem_singleton_iff]
  refine ⟨fun h => (key q h.1.1).1 h, fun h => (key q fun i => ?_).2 h⟩
  rw [h]
  exact div_nonneg (mul_nonneg (mul_nonneg hE (hb i)) (Real.rpow_pos_of_pos (hp i) _).le) hM.le

omit [Fintype ι] in
/-- Two value functions that rank the feasible plans in the same way have the same maximizers. -/
private lemma maximizers_congr {α β : Type*} [Preorder α] [Preorder β] {S : Set (ι → ℝ)}
    {F : (ι → ℝ) → α} {G : (ι → ℝ) → β} (h : ∀ q ∈ S, ∀ q' ∈ S, F q' ≤ F q ↔ G q' ≤ G q) :
    maximizers (Preference.ofUtility F) S = maximizers (Preference.ofUtility G) S := by
  ext q
  simp only [mem_maximizers_ofUtility, isMaxOn_iff]
  exact and_congr_right fun hq => forall₂_congr fun q' hq' => h q hq q' hq'

/-- **CES demand with ordinary sums,** for elasticity `σ > 1`, positive prices, a nonnegative
budget, and nonnegative weights that are not all zero. The comparison covers every affordable
nonnegative bundle, including those with zero quantities. -/
theorem maximizers_cesSum_finite {b p : ι → ℝ} (hσ : 1 < σ) (hE : 0 ≤ E) (hb : ∀ i, 0 ≤ b i)
    (hb_pos : ∃ i, 0 < b i) (hp : ∀ i, 0 < p i) :
    maximizers (Preference.ofUtility fun q : ι → ℝ =>
        (∑ i, b i ^ (1 / σ) * q i ^ ((σ - 1) / σ)) ^ (σ / (σ - 1)))
        {q | (∀ i, 0 ≤ q i) ∧ ∑ i, p i * q i ≤ E} =
      {fun i => E * b i * p i ^ (-σ) / ∑ k, b k * p k ^ (1 - σ)} := by
  let _ : MeasurableSpace ι := ⊤
  have : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  have hσ0 : 0 < σ := by linarith
  have hterm : ∀ q : ι → ℝ, (∀ i, 0 ≤ q i) → ∀ i, 0 ≤ b i ^ (1 / σ) * q i ^ ((σ - 1) / σ) :=
    fun q hq i => mul_nonneg (Real.rpow_nonneg (hb i) _) (Real.rpow_nonneg (hq i) _)
  have hvalue : ∀ q : ι → ℝ, (∀ i, 0 ≤ q i) → cesAggregator Measure.count σ b q =
      ENNReal.ofReal ((∑ i, b i ^ (1 / σ) * q i ^ ((σ - 1) / σ)) ^ (σ / (σ - 1))) := fun q hq => by
    rw [cesAggregator, lintegral_count, tsum_fintype, ← ENNReal.ofReal_rpow_of_nonneg
      (Finset.sum_nonneg fun i _ => hterm q hq i) (div_pos hσ0 (by linarith)).le,
      ENNReal.ofReal_sum_of_nonneg fun i _ => hterm q hq i]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (hb i) (one_div_pos.2 hσ0).le,
      ENNReal.ofReal_rpow_of_nonneg (hq i) (div_pos (by linarith) hσ0).le,
      ENNReal.ofReal_mul (Real.rpow_nonneg (hb i) _)]
  rw [← maximizers_cesAggregator_finite hσ0 hσ.ne' hE hb hb_pos hp]
  refine maximizers_congr fun q hq q' hq' => ?_
  rw [hvalue q hq.1, hvalue q' hq'.1, ENNReal.ofReal_le_ofReal_iff
    (Real.rpow_nonneg (Finset.sum_nonneg fun i _ => hterm q hq.1 i) _)]

/-- **Spending in proportion to the weights,** for `0 < ρ < 1` and finitely many goods. It is the
only plan that maximizes `∑ w * (X / w) ^ ρ` among nonnegative plans with total spending at most
`E`. -/
theorem maximizers_spending_finite {w : ι → ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hE : 0 ≤ E)
    (hw : ∀ i, 0 ≤ w i) (hw_pos : 0 < ∑ i, w i) :
    maximizers (Preference.ofUtility fun X : ι → ℝ => ∑ i, w i * (X i / w i) ^ ρ)
        {X | (∀ i, 0 ≤ X i) ∧ ∑ i, X i ≤ E} =
      {fun i => E * w i / ∑ k, w k} := by
  let _ : MeasurableSpace ι := ⊤
  have : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  have key : ∀ X : ι → ℝ, (∀ i, 0 ≤ X i) → _ := fun X hX =>
    mem_maximizers_spending_iff (μ := (Measure.count : Measure ι)) (X := X) hρ0.ne' hρ1 hE hw
      Integrable.of_finite (by simpa only [integral_count] using hw_pos) hX
  simp only [integral_count, Filter.EventuallyEq, Measure.ae_count_iff, ← funext_iff,
    Integrable.of_finite, true_and] at key
  have hterm : ∀ X : ι → ℝ, (∀ i, 0 ≤ X i) → ∀ i, 0 ≤ w i * (X i / w i) ^ ρ := fun X hX i =>
    mul_nonneg (hw i) (Real.rpow_nonneg (div_nonneg (hX i) (hw i)) _)
  have hvalue : ∀ X : ι → ℝ, (∀ i, 0 ≤ X i) →
      ∫⁻ i, ENNReal.ofReal (w i) * ENNReal.ofReal (X i / w i) ^ ρ ∂(Measure.count : Measure ι) =
        ENNReal.ofReal (∑ i, w i * (X i / w i) ^ ρ) := fun X hX => by
    rw [lintegral_count, tsum_fintype, ENNReal.ofReal_sum_of_nonneg fun i _ => hterm X hX i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (div_nonneg (hX i) (hw i)) hρ0.le, ENNReal.ofReal_mul (hw i)]
  rw [maximizers_congr (G := fun X : ι → ℝ => (∫⁻ i, ENNReal.ofReal (w i) *
    ENNReal.ofReal (X i / w i) ^ ρ ∂(Measure.count : Measure ι)) ^ (1 / ρ)) fun X hX Y hY => by
      rw [hvalue X hX.1, hvalue Y hY.1, ENNReal.rpow_le_rpow_iff (one_div_pos.2 hρ0),
        ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun i _ => hterm X hX.1 i)]]
  ext X
  rw [Set.mem_singleton_iff]
  refine ⟨fun h => (key X h.1.1).1 h, fun h => (key X fun i => ?_).2 h⟩
  rw [h]; exact div_nonneg (mul_nonneg hE (hw i)) hw_pos.le

end MathEconLib.Demand
