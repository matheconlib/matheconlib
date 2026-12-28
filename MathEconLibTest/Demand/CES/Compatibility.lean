/-
Copyright (c) 2026 Feng Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Feng Lin
-/
module

import MathEconLib.Demand.CES

/-!
# API pins for CES demand

The CES layer is young, so its public API is pinned here rather than in `ApiStability.lean`. This
file is a `module` that imports only the layer's umbrella, so it sees only what the umbrella
re-exports publicly, and a missing export fails the build. Each `example` restates a public
declaration with its full type and proves it by the declaration itself, or checks by `rfl` what a
definition unfolds to. It checks the three definitions, the demand theorems, the results on cost and
the price index, and the results for finitely many goods.
-/

open MeasureTheory MathEconLib.Choice MathEconLib.Preferences MathEconLib.Demand
open scoped ENNReal

universe u

namespace MathEconLibTest.Demand.CES.Compatibility

/-! ## Definitions -/

noncomputable example : ∀ {Good : Type u} [MeasurableSpace Good],
    Measure Good → ℝ → (Good → ℝ) → (Good → ℝ) → ℝ≥0∞ :=
  @cesAggregator

example : ∀ {Good : Type u} [MeasurableSpace Good] (μ : Measure Good) (σ : ℝ) (b q : Good → ℝ),
    cesAggregator μ σ b q =
      (∫⁻ i, ENNReal.ofReal (b i) ^ (1 / σ) * ENNReal.ofReal (q i) ^ ((σ - 1) / σ) ∂μ) ^
        (σ / (σ - 1)) :=
  fun _ _ _ _ ↦ rfl

noncomputable example : ∀ {Good : Type u} [MeasurableSpace Good],
    Measure Good → ℝ → (Good → ℝ) → (Good → ℝ) → ℝ :=
  @cesPriceIndex

example : ∀ {Good : Type u} [MeasurableSpace Good] (μ : Measure Good) (σ : ℝ) (b p : Good → ℝ),
    cesPriceIndex μ σ b p = (∫ i, b i * p i ^ (1 - σ) ∂μ) ^ (1 / (1 - σ)) :=
  fun _ _ _ _ ↦ rfl

noncomputable example : ∀ {Good : Type u} [MeasurableSpace Good],
    Measure Good → ℝ → (Good → ℝ) → (Good → ℝ) → ℝ → Good → ℝ :=
  @cesDemand

example : ∀ {Good : Type u} [MeasurableSpace Good] (μ : Measure Good) (σ : ℝ) (b p : Good → ℝ)
    (E : ℝ) (i : Good),
    cesDemand μ σ b p E i =
      b i * (p i / cesPriceIndex μ σ b p) ^ (-σ) * (E / cesPriceIndex μ σ b p) :=
  fun _ _ _ _ _ _ ↦ rfl

/-! ## Demand -/

example : ∀ {Good : Type u} [MeasurableSpace Good] {μ : Measure Good} {ρ E : ℝ}
    {w X : Good → ℝ}, ρ ≠ 0 → ρ < 1 → 0 ≤ E → (∀ i, 0 ≤ w i) → Integrable w μ →
    0 < ∫ i, w i ∂μ → (∀ i, 0 ≤ X i) →
    (X ∈ maximizers (Preference.ofUtility fun Y : Good → ℝ =>
          (∫⁻ i, ENNReal.ofReal (w i) * ENNReal.ofReal (Y i / w i) ^ ρ ∂μ) ^ (1 / ρ))
        {Y | (∀ i, 0 ≤ Y i) ∧ Integrable Y μ ∧ ∫ i, Y i ∂μ ≤ E} ↔
      X =ᵐ[μ] fun i => E * w i / ∫ k, w k ∂μ) :=
  @mem_maximizers_spending_iff

example : ∀ {Good : Type u} [MeasurableSpace Good] {μ : Measure Good} {σ : ℝ} {b p : Good → ℝ},
    0 < ∫ i, b i * p i ^ (1 - σ) ∂μ → 0 < cesPriceIndex μ σ b p :=
  @cesPriceIndex_pos

example : ∀ {Good : Type u} [MeasurableSpace Good] {μ : Measure Good} {σ E : ℝ}
    {b p : Good → ℝ}, σ ≠ 1 → (∀ i, 0 < p i) → 0 < ∫ i, b i * p i ^ (1 - σ) ∂μ → ∀ i : Good,
    cesDemand μ σ b p E i = E * b i * p i ^ (-σ) / ∫ k, b k * p k ^ (1 - σ) ∂μ :=
  @cesDemand_eq

example : ∀ {Good : Type u} [MeasurableSpace Good] {μ : Measure Good} {σ E : ℝ}
    {b p : Good → ℝ}, 0 ≤ E → (∀ i, 0 ≤ b i) → (∀ i, 0 < p i) →
    0 < ∫ i, b i * p i ^ (1 - σ) ∂μ → ∀ i : Good, 0 ≤ cesDemand μ σ b p E i :=
  @cesDemand_nonneg

example : ∀ {Good : Type u} [MeasurableSpace Good] {μ : Measure Good} {σ E : ℝ}
    {b p : Good → ℝ}, (∀ i, 0 < p i) → 0 < ∫ i, b i * p i ^ (1 - σ) ∂μ → ∀ i : Good,
    p i * cesDemand μ σ b p E i = b i * (p i / cesPriceIndex μ σ b p) ^ (1 - σ) * E :=
  @mul_cesDemand

example : ∀ {Good : Type u} [MeasurableSpace Good] {μ : Measure Good} {σ E : ℝ}
    {b p : Good → ℝ}, σ ≠ 1 → (∀ i, 0 < p i) → 0 < ∫ i, b i * p i ^ (1 - σ) ∂μ →
    ∫ i, p i * cesDemand μ σ b p E i ∂μ = E :=
  @integral_mul_cesDemand

example : ∀ {Good : Type u} [MeasurableSpace Good] {μ : Measure Good} {σ E : ℝ}
    {b p q : Good → ℝ}, 0 < σ → σ ≠ 1 → 0 ≤ E → (∀ i, 0 ≤ b i) → (∀ i, 0 < p i) →
    Integrable (fun i => b i * p i ^ (1 - σ)) μ → 0 < ∫ i, b i * p i ^ (1 - σ) ∂μ →
    (∀ i, 0 ≤ q i) →
    (q ∈ maximizers (Preference.ofUtility (cesAggregator μ σ b))
        {q' | (∀ i, 0 ≤ q' i) ∧ Integrable (fun i => p i * q' i) μ ∧ ∫ i, p i * q' i ∂μ ≤ E} ↔
      q =ᵐ[μ] cesDemand μ σ b p E) :=
  @mem_maximizers_cesAggregator_iff_ae_eq_cesDemand

/-! ## Price index and least cost -/

example : ∀ {Good : Type u} [MeasurableSpace Good] {μ : Measure Good} {σ E : ℝ}
    {b p : Good → ℝ}, 0 < σ → σ ≠ 1 → 0 ≤ E → (∀ i, 0 ≤ b i) → (∀ i, 0 < p i) →
    Integrable (fun i => b i * p i ^ (1 - σ)) μ → 0 < ∫ i, b i * p i ^ (1 - σ) ∂μ →
    cesAggregator μ σ b (cesDemand μ σ b p E) = ENNReal.ofReal (E / cesPriceIndex μ σ b p) :=
  @cesAggregator_cesDemand

example : ∀ {Good : Type u} [MeasurableSpace Good] {μ : Measure Good} {σ E : ℝ}
    {b p q : Good → ℝ}, 0 < σ → σ ≠ 1 → (∀ i, 0 ≤ b i) → (∀ i, 0 < p i) →
    Integrable (fun i => b i * p i ^ (1 - σ)) μ → 0 < ∫ i, b i * p i ^ (1 - σ) ∂μ →
    (∀ i, 0 ≤ q i) → Integrable (fun i => p i * q i) μ → ∫ i, p i * q i ∂μ ≤ E →
    cesAggregator μ σ b q ≤ ENNReal.ofReal (E / cesPriceIndex μ σ b p) :=
  @cesAggregator_le_div_cesPriceIndex

example : ∀ {Good : Type u} [MeasurableSpace Good] {μ : Measure Good} {σ : ℝ}
    {b p q : Good → ℝ}, 0 < σ → σ ≠ 1 → (∀ i, 0 ≤ b i) → (∀ i, 0 < p i) →
    Integrable (fun i => b i * p i ^ (1 - σ)) μ → 0 < ∫ i, b i * p i ^ (1 - σ) ∂μ →
    (∀ i, 0 ≤ q i) → Integrable (fun i => p i * q i) μ →
    ENNReal.ofReal (cesPriceIndex μ σ b p) * cesAggregator μ σ b q ≤
      ENNReal.ofReal (∫ i, p i * q i ∂μ) :=
  @cesPriceIndex_mul_cesAggregator_le

example : ∀ {Good : Type u} [MeasurableSpace Good] {μ : Measure Good} {σ : ℝ}
    {b p q : Good → ℝ}, 0 < σ → σ ≠ 1 → (∀ i, 0 ≤ b i) → (∀ i, 0 < p i) →
    Integrable (fun i => b i * p i ^ (1 - σ)) μ → 0 < ∫ i, b i * p i ^ (1 - σ) ∂μ →
    (∀ i, 0 ≤ q i) → Integrable (fun i => p i * q i) μ →
    (ENNReal.ofReal (∫ i, p i * q i ∂μ) =
        ENNReal.ofReal (cesPriceIndex μ σ b p) * cesAggregator μ σ b q ↔
      q =ᵐ[μ] cesDemand μ σ b p (∫ i, p i * q i ∂μ)) :=
  @cost_eq_cesPriceIndex_mul_iff_ae_eq_cesDemand

example : ∀ {Good : Type u} [MeasurableSpace Good] {μ : Measure Good} {σ Q : ℝ}
    {b p q : Good → ℝ}, 0 < σ → σ ≠ 1 → 0 ≤ Q → (∀ i, 0 ≤ b i) → (∀ i, 0 < p i) →
    Integrable (fun i => b i * p i ^ (1 - σ)) μ → 0 < ∫ i, b i * p i ^ (1 - σ) ∂μ →
    (∀ i, 0 ≤ q i) → Integrable (fun i => p i * q i) μ →
    (ENNReal.ofReal Q ≤ cesAggregator μ σ b q ∧
        IsMinOn (fun q' => ∫ i, p i * q' i ∂μ) {q' | (∀ i, 0 ≤ q' i) ∧
          Integrable (fun i => p i * q' i) μ ∧ ENNReal.ofReal Q ≤ cesAggregator μ σ b q'} q ↔
      q =ᵐ[μ] cesDemand μ σ b p (Q * cesPriceIndex μ σ b p)) :=
  @isMinOn_cost_cesAggregator_iff_ae_eq_cesDemand

example : ∀ {Good : Type u} [MeasurableSpace Good] {μ : Measure Good} {σ Q : ℝ}
    {b p : Good → ℝ}, 0 < σ → σ ≠ 1 → 0 ≤ Q → (∀ i, 0 ≤ b i) → (∀ i, 0 < p i) →
    Integrable (fun i => b i * p i ^ (1 - σ)) μ → 0 < ∫ i, b i * p i ^ (1 - σ) ∂μ →
    IsLeast ((fun q' : Good → ℝ => ∫ i, p i * q' i ∂μ) '' {q' | (∀ i, 0 ≤ q' i) ∧
        Integrable (fun i => p i * q' i) μ ∧ ENNReal.ofReal Q ≤ cesAggregator μ σ b q'})
      (Q * cesPriceIndex μ σ b p) :=
  @isLeast_cost_cesAggregator

/-! ## Finitely many goods -/

example : ∀ {ι : Type u} [Fintype ι] {σ : ℝ} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Nonempty ι] {b q : ι → ℝ}, (∀ i, 0 < b i) → (∀ i, 0 < q i) →
    cesAggregator Measure.count σ b q =
      ENNReal.ofReal ((∑ i, b i ^ (1 / σ) * q i ^ ((σ - 1) / σ)) ^ (σ / (σ - 1))) :=
  @cesAggregator_count

example : ∀ {ι : Type u} [Fintype ι] {σ E : ℝ} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {b p : ι → ℝ}, 0 < σ → σ ≠ 1 → 0 ≤ E → (∀ i, 0 ≤ b i) → (∃ i, 0 < b i) → (∀ i, 0 < p i) →
    maximizers (Preference.ofUtility (cesAggregator Measure.count σ b))
        {q | (∀ i, 0 ≤ q i) ∧ ∑ i, p i * q i ≤ E} =
      {fun i => E * b i * p i ^ (-σ) / ∑ k, b k * p k ^ (1 - σ)} :=
  @maximizers_cesAggregator_finite

example : ∀ {ι : Type u} [Fintype ι] {σ E : ℝ} {b p : ι → ℝ}, 1 < σ → 0 ≤ E → (∀ i, 0 ≤ b i) →
    (∃ i, 0 < b i) → (∀ i, 0 < p i) →
    maximizers (Preference.ofUtility fun q : ι → ℝ =>
        (∑ i, b i ^ (1 / σ) * q i ^ ((σ - 1) / σ)) ^ (σ / (σ - 1)))
        {q | (∀ i, 0 ≤ q i) ∧ ∑ i, p i * q i ≤ E} =
      {fun i => E * b i * p i ^ (-σ) / ∑ k, b k * p k ^ (1 - σ)} :=
  @maximizers_cesSum_finite

example : ∀ {ι : Type u} [Fintype ι] {ρ E : ℝ} {w : ι → ℝ}, 0 < ρ → ρ < 1 → 0 ≤ E →
    (∀ i, 0 ≤ w i) → 0 < ∑ i, w i →
    maximizers (Preference.ofUtility fun X : ι → ℝ => ∑ i, w i * (X i / w i) ^ ρ)
        {X | (∀ i, 0 ≤ X i) ∧ ∑ i, X i ≤ E} =
      {fun i => E * w i / ∑ k, w k} :=
  @maximizers_spending_finite

end MathEconLibTest.Demand.CES.Compatibility
