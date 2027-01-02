/-
Copyright (c) 2026 Jingyuan Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingyuan Li
-/
module

import MathEconLib

/-!
# First-order stochastic dominance: API pins

This client imports only the public `MathEconLib` umbrella. The pins fix the agreed statements from
#415: the generic carrier on a preordered measurable space, the exact hypotheses of the
expected-utility comparison, the bounded equivalence, monotone pushforwards, and the direction of
the real-line tail, CDF, and Dirac results. `StochasticLE μ ν` reads "μ is stochastically below
ν", so upper tails and expectations are larger under `ν` and the CDF is larger under `μ`.

Numerical applications live in `MathEconLibExamples/ValueDistribution/StochasticDominance.lean`.
-/

set_option linter.privateModule false

open MeasureTheory ProbabilityTheory Set MathEconLib
open scoped ENNReal

universe u v

namespace MathEconLibTest.StochasticDominance

/-! ## Generic carrier -/

example : ∀ {α : Type u} [MeasurableSpace α] [Preorder α], Measure α → Measure α → Prop :=
  @StochasticLE

example : ∀ {α : Type u} [MeasurableSpace α] [Preorder α] {μ ν : Measure α},
    StochasticLE μ ν ↔ ∀ ⦃s : Set α⦄, MeasurableSet s → IsUpperSet s → μ s ≤ ν s :=
  Iff.rfl

example : ∀ {α : Type u} [MeasurableSpace α] [Preorder α] (μ : Measure α), StochasticLE μ μ :=
  @StochasticLE.refl

example : ∀ {α : Type u} [MeasurableSpace α] [Preorder α] {μ ν ρ : Measure α},
    StochasticLE μ ν → StochasticLE ν ρ → StochasticLE μ ρ :=
  @StochasticLE.trans

example : ∀ {α : Type u} [MeasurableSpace α] [Preorder α] {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν], StochasticLE μ ν →
    ∀ {s : Set α}, MeasurableSet s → IsLowerSet s → ν s ≤ μ s :=
  @StochasticLE.measure_le_of_isLowerSet

/-! ## Expected-utility comparison -/

example : ∀ {α : Type u} [MeasurableSpace α] [Preorder α] {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν], StochasticLE μ ν →
    ∀ {f : α → ℝ}, Measurable f → Monotone f → Integrable f μ → Integrable f ν →
      ∫ x, f x ∂μ ≤ ∫ x, f x ∂ν :=
  @StochasticLE.integral_le

example : ∀ {α : Type u} [MeasurableSpace α] [Preorder α] {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν],
    (∀ f : α → ℝ, Measurable f → Monotone f → (∃ C, ∀ x, |f x| ≤ C) →
      ∫ x, f x ∂μ ≤ ∫ x, f x ∂ν) → StochasticLE μ ν :=
  @StochasticLE.of_forall_integral_le

example : ∀ {α : Type u} [MeasurableSpace α] [Preorder α] {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
    StochasticLE μ ν ↔ ∀ f : α → ℝ, Measurable f → Monotone f → (∃ C, ∀ x, |f x| ≤ C) →
      ∫ x, f x ∂μ ≤ ∫ x, f x ∂ν :=
  @stochasticLE_iff_forall_integral_le

/-! ## Constructions -/

example : ∀ {α : Type u} [MeasurableSpace α] [Preorder α] {μ ν : Measure α} {β : Type v}
    [MeasurableSpace β] [Preorder β], StochasticLE μ ν → ∀ {g : α → β}, Measurable g →
    Monotone g → StochasticLE (μ.map g) (ν.map g) :=
  @StochasticLE.map

example : ∀ {α : Type u} [MeasurableSpace α] [Preorder α] {μ₁ μ₂ ν₁ ν₂ : Measure α},
    StochasticLE μ₁ ν₁ → StochasticLE μ₂ ν₂ → StochasticLE (μ₁ + μ₂) (ν₁ + ν₂) :=
  @StochasticLE.add

example : ∀ {α : Type u} [MeasurableSpace α] [Preorder α] {μ ν : Measure α},
    StochasticLE μ ν → ∀ c : ℝ≥0∞, StochasticLE (c • μ) (c • ν) :=
  @StochasticLE.smul

example : ∀ {α : Type u} [MeasurableSpace α] [Preorder α] {x y : α}, x ≤ y →
    StochasticLE (Measure.dirac x) (Measure.dirac y) :=
  @StochasticLE.dirac_of_le

/-! ## The real line: tails, CDFs, antisymmetry, and point masses -/

example : ∀ {μ ν : Measure ℝ}, StochasticLE μ ν → ∀ t : ℝ, μ (Ioi t) ≤ ν (Ioi t) :=
  @StochasticLE.measure_Ioi_le

example : ∀ {μ ν : Measure ℝ}, StochasticLE μ ν → ∀ t : ℝ, μ (Ici t) ≤ ν (Ici t) :=
  @StochasticLE.measure_Ici_le

example : ∀ {μ ν : Measure ℝ} [IsFiniteMeasure ν],
    StochasticLE μ ν ↔ ∀ t, μ (Ioi t) ≤ ν (Ioi t) :=
  @stochasticLE_iff_forall_measure_Ioi_le

example : ∀ {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
    StochasticLE μ ν ↔ ∀ t, cdf ν t ≤ cdf μ t :=
  @stochasticLE_iff_forall_cdf_le

example : ∀ {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
    StochasticLE μ ν → StochasticLE ν μ → μ = ν :=
  @StochasticLE.antisymm

example : ∀ {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
    StochasticLE μ ν ↔ ∀ u : ℝ → ℝ, Monotone u → (∃ C, ∀ x, |u x| ≤ C) →
      ∫ x, u x ∂μ ≤ ∫ x, u x ∂ν :=
  @stochasticLE_iff_forall_integral_le_of_real

example : ∀ {x y : ℝ}, StochasticLE (Measure.dirac x) (Measure.dirac y) ↔ x ≤ y :=
  @stochasticLE_dirac_iff

/-! ## Demand -/

example : ∀ {D₁ D₂ : ValueDistribution}, StochasticLE (D₁ : Measure ℝ) (D₂ : Measure ℝ) →
    ∀ price : ℝ, D₁.probAtLeast price ≤ D₂.probAtLeast price :=
  @ValueDistribution.probAtLeast_le_of_stochasticLE

/-! ## Finite-dimensional upper-right orthants -/

example : ∀ {n : ℕ} {μ ν : Measure (Fin n → ℝ)}, StochasticLE μ ν →
    ∀ a : Fin n → ℝ, μ (upperRightOrthant a) ≤ ν (upperRightOrthant a) :=
  @StochasticLE.measure_upperRightOrthant_le

/-! ### Orthant comparison is strictly weaker in two dimensions

The diagonal and anti-diagonal measures below have the same comparison on every strict
upper-right orthant, but the anti-diagonal measure is not stochastically below the diagonal one:
the upper set `{x | 1 ≤ x 0 + x 1}` separates them. -/

private def v00 : Fin 2 → ℝ := ![0, 0]
private def v01 : Fin 2 → ℝ := ![0, 1]
private def v10 : Fin 2 → ℝ := ![1, 0]
private def v11 : Fin 2 → ℝ := ![1, 1]

private def sumOne : Set (Fin 2 → ℝ) := {x | 1 ≤ x 0 + x 1}

private noncomputable def μ : Measure (Fin 2 → ℝ) :=
  (2 : ENNReal)⁻¹ • Measure.dirac v00 + (2 : ENNReal)⁻¹ • Measure.dirac v11

private noncomputable def ν : Measure (Fin 2 → ℝ) :=
  (2 : ENNReal)⁻¹ • Measure.dirac v01 + (2 : ENNReal)⁻¹ • Measure.dirac v10

private instance : IsProbabilityMeasure μ :=
  ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩

private instance : IsProbabilityMeasure ν :=
  ⟨by simp [ν, ENNReal.inv_two_add_inv_two]⟩

private lemma orthant_le (t : Fin 2 → ℝ) : ν (upperRightOrthant t) ≤ μ (upperRightOrthant t) := by
  classical
  simp [μ, ν, add_apply, smul_apply,
    Measure.dirac_apply, Set.indicator_apply, upperRightOrthant, v00, v01, v10, v11,
    Fin.forall_fin_two, smul_eq_mul]
  by_cases h00 : t 0 < 0 <;> by_cases h01 : t 1 < 0 <;>
    by_cases h10 : t 0 < 1 <;> by_cases h11 : t 1 < 1 <;>
    simp_all [ENNReal.inv_two_add_inv_two] <;>
      split_ifs at * <;> simp_all <;> linarith

private lemma measurable_sumOne : MeasurableSet sumOne := by
  exact measurableSet_le measurable_const
    ((measurable_pi_apply 0).add (measurable_pi_apply 1))

private lemma isUpperSet_sumOne : IsUpperSet sumOne := by
  intro x y hxy hx
  exact hx.trans (add_le_add (hxy 0) (hxy 1))

private lemma μ_sumOne : μ sumOne = 1 / 2 := by
  classical
  simp [μ, add_apply, smul_apply,
    Measure.dirac_apply, sumOne, v00, v11, smul_eq_mul]

private lemma ν_sumOne : ν sumOne = 1 := by
  classical
  simp [ν, add_apply, smul_apply,
    sumOne, v01, v10, smul_eq_mul, ENNReal.inv_two_add_inv_two]

example : ∃ μ' ν' : Measure (Fin 2 → ℝ), IsProbabilityMeasure μ' ∧ IsProbabilityMeasure ν' ∧
    (∀ t, ν' (upperRightOrthant t) ≤ μ' (upperRightOrthant t)) ∧ ¬ StochasticLE ν' μ' := by
  refine ⟨μ, ν, inferInstance, inferInstance, orthant_le, ?_⟩
  intro h
  have hle := h measurable_sumOne isUpperSet_sumOne
  rw [μ_sumOne, ν_sumOne] at hle
  norm_num at hle

end MathEconLibTest.StochasticDominance
