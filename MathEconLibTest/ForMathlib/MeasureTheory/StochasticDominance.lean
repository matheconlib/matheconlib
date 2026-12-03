/-
Copyright (c) 2026 Jingyuan Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingyuan Li
-/
module

public import MathEconLib.ForMathlib.MeasureTheory.StochasticDominance
public import MathEconLib.ValueDistribution.StochasticDominance

/-!
# First-order stochastic dominance: API pins

These pins fix the agreed public statements from #415: the generic carrier on a preordered
measurable space, the integrability hypotheses of the expected-utility comparison, and the
direction of the tail, CDF, and Dirac statements. `StochasticLE μ ν` reads "μ is stochastically
below ν", so upper tails and expectations are larger under `ν` and the CDF is larger under `μ`.
-/

open MeasureTheory ProbabilityTheory Set MathEconLib
open scoped ENNReal

universe u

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

example : ∀ {α : Type u} [MeasurableSpace α] [Preorder α] {μ ν : Measure α} {β : Type u}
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

/-! ## Boundary check: the order compares closed as well as open tails -/

/-- A point mass at `1` is not stochastically below a point mass at `0`, even though the open tail
`Ioi 1` has mass zero under both. -/
example : ¬ StochasticLE (Measure.dirac (1 : ℝ)) (Measure.dirac 0) := by
  rw [stochasticLE_dirac_iff]
  norm_num

end MathEconLibTest.StochasticDominance
