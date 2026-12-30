/-
Copyright (c) 2026 Feng Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Feng Lin
-/
module

import MathEconLib.Spatial.Gravity

/-!
# API pins for the trade equations

The gravity layer is young, so its public API is pinned here rather than in `ApiStability.lean`.
This file is a `module` that imports only the layer's umbrella, so it sees only what the umbrella
re-exports publicly, and a missing export fails the build. Each `example` restates a public
declaration with its full type and proves it by the declaration itself, or checks by `rfl` what a
definition unfolds to.
-/

open MathEconLib.Spatial.Gravity MeasureTheory

universe u v

namespace MathEconLibTest.Spatial.Gravity.Compatibility

/-! ## Trade kernel -/

example : ∀ (I : Type u) (J : Type v) [MeasurableSpace I] [MeasurableSpace J], Type (max u v) :=
  @TradeKernel

example : ∀ {I : Type u} {J : Type v} [MeasurableSpace I] [MeasurableSpace J] (toFun : I → J → ℝ),
    (∀ i j, 0 ≤ toFun i j) → Measurable (Function.uncurry toFun) → TradeKernel I J :=
  @TradeKernel.mk

example : ∀ {I : Type u} {J : Type v} [MeasurableSpace I] [MeasurableSpace J],
    TradeKernel I J → I → J → ℝ :=
  @TradeKernel.toFun

example : ∀ {I : Type u} {J : Type v} [MeasurableSpace I] [MeasurableSpace J]
    (K : TradeKernel I J) (i : I) (j : J), 0 ≤ K.toFun i j :=
  @TradeKernel.nonneg

example : ∀ {I : Type u} {J : Type v} [MeasurableSpace I] [MeasurableSpace J]
    (K : TradeKernel I J), Measurable (Function.uncurry K.toFun) :=
  @TradeKernel.measurable

example : ∀ {I : Type u} {J : Type v} [MeasurableSpace I] [MeasurableSpace J]
    (K : TradeKernel I J), DFunLike.coe K = K.toFun :=
  fun _ ↦ rfl

/-! ## Trade costs -/

example : ∀ (I : Type u) (J : Type v) [MeasurableSpace I] [MeasurableSpace J], Type (max u v) :=
  @TradeCosts

example : ∀ {I : Type u} {J : Type v} [MeasurableSpace I] [MeasurableSpace J] (toFun : I → J → ℝ),
    (∀ i j, 0 < toFun i j) → Measurable (Function.uncurry toFun) → TradeCosts I J :=
  @TradeCosts.mk

example : ∀ {I : Type u} {J : Type v} [MeasurableSpace I] [MeasurableSpace J],
    TradeCosts I J → I → J → ℝ :=
  @TradeCosts.toFun

example : ∀ {I : Type u} {J : Type v} [MeasurableSpace I] [MeasurableSpace J]
    (τ : TradeCosts I J) (i : I) (j : J), 0 < τ.toFun i j :=
  @TradeCosts.pos

example : ∀ {I : Type u} {J : Type v} [MeasurableSpace I] [MeasurableSpace J]
    (τ : TradeCosts I J), Measurable (Function.uncurry τ.toFun) :=
  @TradeCosts.measurable

example : ∀ {I : Type u} {J : Type v} [MeasurableSpace I] [MeasurableSpace J]
    (τ : TradeCosts I J), DFunLike.coe τ = τ.toFun :=
  fun _ ↦ rfl

/-! ## Kernel from trade costs, and sales -/

noncomputable example : ∀ {I : Type u} {J : Type v} [MeasurableSpace I] [MeasurableSpace J],
    TradeCosts I J → ℝ → TradeKernel I J :=
  @TradeCosts.kernel

example : ∀ {I : Type u} {J : Type v} [MeasurableSpace I] [MeasurableSpace J]
    (τ : TradeCosts I J) (ϕ : ℝ) (i : I) (j : J), τ.kernel ϕ i j = τ i j ^ (-ϕ) :=
  fun _ _ _ _ ↦ rfl

noncomputable example : ∀ {I : Type u} {J : Type v} [MeasurableSpace I] [MeasurableSpace J],
    TradeKernel I J → ℝ → (I → ℝ) → (J → ℝ) → (J → ℝ) → I → J → ℝ :=
  @sales

example : ∀ {I : Type u} {J : Type v} [MeasurableSpace I] [MeasurableSpace J]
    (K : TradeKernel I J) (ϕ : ℝ) (p : I → ℝ) (P E : J → ℝ) (i : I) (j : J),
    sales K ϕ p P E i j = K i j * p i ^ (-ϕ) * P j ^ ϕ * E j :=
  fun _ _ _ _ _ _ _ ↦ rfl

example : ∀ {I : Type u} {J : Type v} [MeasurableSpace I] [MeasurableSpace J]
    (τ : TradeCosts I J) (ϕ : ℝ) {p : I → ℝ} {i : I}, 0 ≤ p i → ∀ j : J,
    τ.kernel ϕ i j * p i ^ (-ϕ) = (τ i j * p i) ^ (-ϕ) :=
  @TradeCosts.kernel_mul_price_rpow

/-! ## The equations -/

example : ∀ {I : Type u} {J : Type v} [MeasurableSpace I] [MeasurableSpace J],
    Measure I → Measure J → TradeKernel I J → ℝ → (I → ℝ) → (J → ℝ) → (I → ℝ) → (J → ℝ) →
      (I → J → ℝ) → Prop :=
  @TradeEquations

/-- The constructor lists every hypothesis of `TradeEquations`. -/
example : ∀ {I : Type u} {J : Type v} [MeasurableSpace I] [MeasurableSpace J]
    {μI : Measure I} {μJ : Measure J} {K : TradeKernel I J} {ϕ : ℝ} {p : I → ℝ} {P : J → ℝ}
    {Y : I → ℝ} {E : J → ℝ} {X : I → J → ℝ},
    ϕ ≠ 0 → (∀ i, 0 < p i) → (∀ j, 0 < P j) → (∀ i, 0 < Y i) → (∀ j, 0 < E j) →
    Measurable p → Measurable P → Measurable Y → Measurable E →
    (∀ j, P j ^ (-ϕ) = ∫ i, K i j * p i ^ (-ϕ) ∂μI) → X = sales K ϕ p P E →
    (∀ i, Y i = ∫ j, X i j ∂μJ) → TradeEquations μI μJ K ϕ p P Y E X :=
  @TradeEquations.mk

/-- The twelve fields of `TradeEquations`, by name. -/
example {I : Type u} {J : Type v} [MeasurableSpace I] [MeasurableSpace J]
    {μI : Measure I} {μJ : Measure J} {K : TradeKernel I J} {ϕ : ℝ} {p : I → ℝ} {P : J → ℝ}
    {Y : I → ℝ} {E : J → ℝ} {X : I → J → ℝ} (h : TradeEquations μI μJ K ϕ p P Y E X) :
    ϕ ≠ 0 ∧ (∀ i, 0 < p i) ∧ (∀ j, 0 < P j) ∧ (∀ i, 0 < Y i) ∧ (∀ j, 0 < E j) ∧
      Measurable p ∧ Measurable P ∧ Measurable Y ∧ Measurable E ∧
      (∀ j, P j ^ (-ϕ) = ∫ i, K i j * p i ^ (-ϕ) ∂μI) ∧ X = sales K ϕ p P E ∧
      (∀ i, Y i = ∫ j, X i j ∂μJ) :=
  ⟨h.elasticity_ne_zero, h.p_pos, h.P_pos, h.Y_pos, h.E_pos, h.p_meas, h.P_meas, h.Y_meas,
    h.E_meas, h.price_index, h.demand, h.income⟩

example : ∀ {I : Type u} {J : Type v} [MeasurableSpace I] [MeasurableSpace J],
    Measure I → Measure J → TradeKernel I J → ℝ → (I → ℝ) → (J → ℝ) → (I → ℝ) → (J → ℝ) → Prop :=
  @PriceEquations

example : ∀ {I : Type u} {J : Type v} [MeasurableSpace I] [MeasurableSpace J]
    (μI : Measure I) (μJ : Measure J) (K : TradeKernel I J) (ϕ : ℝ) (p : I → ℝ) (P : J → ℝ)
    (Y : I → ℝ) (E : J → ℝ),
    PriceEquations μI μJ K ϕ p P Y E ↔
      TradeEquations μI μJ K ϕ p P Y E (sales K ϕ p P E) :=
  fun _ _ _ _ _ _ _ _ ↦ Iff.rfl

/-! ## Theorems -/

example : ∀ {I : Type u} {J : Type v} [MeasurableSpace I] [MeasurableSpace J]
    {μI : Measure I} {μJ : Measure J} {K : TradeKernel I J} {ϕ : ℝ} {p Y : I → ℝ} {P E : J → ℝ}
    {X : I → J → ℝ}, TradeEquations μI μJ K ϕ p P Y E X → ∀ j : J,
    P j = (∫ i, K i j * p i ^ (-ϕ) ∂μI) ^ (-ϕ)⁻¹ :=
  @TradeEquations.price_index_eq

example : ∀ {I : Type u} {J : Type v} [MeasurableSpace I] [MeasurableSpace J]
    {μI : Measure I} {μJ : Measure J} {K : TradeKernel I J} {ϕ : ℝ} {p Y : I → ℝ} {P E : J → ℝ}
    {X : I → J → ℝ}, TradeEquations μI μJ K ϕ p P Y E X → ∀ j : J,
    Integrable (fun i => X i j) μI ∧ (∫ i, X i j ∂μI) = E j :=
  @TradeEquations.integral_sales_eq_expenditure

example : ∀ {I : Type u} {J : Type v} [MeasurableSpace I] [MeasurableSpace J]
    {μI : Measure I} {μJ : Measure J} {K : TradeKernel I J} {ϕ : ℝ} {p Y : I → ℝ} {P E : J → ℝ}
    {X : I → J → ℝ} [SFinite μI] [SFinite μJ], TradeEquations μI μJ K ϕ p P Y E X →
    Integrable E μJ → Integrable Y μI ∧ (∫ i, Y i ∂μI) = ∫ j, E j ∂μJ :=
  @TradeEquations.total_income_eq_total_expenditure

example : ∀ {I : Type u} {J : Type v} [MeasurableSpace I] [MeasurableSpace J]
    {μI : Measure I} {μJ : Measure J} {K : TradeKernel I J} {ϕ : ℝ} {p Y : I → ℝ} {P E : J → ℝ}
    {X : I → J → ℝ},
    TradeEquations μI μJ K ϕ p P Y E X ↔
      PriceEquations μI μJ K ϕ p P Y E ∧ X = sales K ϕ p P E :=
  @tradeEquations_iff_priceEquations

example : ∀ {I : Type u} {J : Type v} [MeasurableSpace I] [MeasurableSpace J]
    {μI : Measure I} {μJ : Measure J} {K : TradeKernel I J} {ϕ : ℝ} {p Y : I → ℝ}
    {P E : J → ℝ}, ϕ ≠ 0 → (∀ i, 0 < p i) → (∀ j, 0 < P j) → (∀ i, 0 < Y i) → (∀ j, 0 < E j) →
    Measurable p → Measurable P → Measurable Y → Measurable E →
    (PriceEquations μI μJ K ϕ p P Y E ↔
      (∀ j, P j ^ (-ϕ) = ∫ i, K i j * p i ^ (-ϕ) ∂μI) ∧
      ∀ i, p i ^ ϕ * Y i = ∫ j, K i j * P j ^ ϕ * E j ∂μJ) :=
  @priceEquations_iff

example : ∀ {I : Type u} {J : Type v} [MeasurableSpace I] [MeasurableSpace J]
    {μI : Measure I} {μJ : Measure J} {K : TradeKernel I J} {ϕ : ℝ} {p Y : I → ℝ}
    {P E : J → ℝ} {a : ℝ}, 0 < a →
    (PriceEquations μI μJ K ϕ p P (a • Y) (a • E) ↔ PriceEquations μI μJ K ϕ p P Y E) :=
  @priceEquations_smul_income_iff

/-! ## Finite sums -/

example : ∀ {I : Type u} {J : Type v} [MeasurableSpace I] [MeasurableSpace J]
    {μI : Measure I} {μJ : Measure J} {K : TradeKernel I J} {ϕ : ℝ} {p Y : I → ℝ} {P E : J → ℝ}
    {X : I → J → ℝ} [Fintype I] [MeasurableSingletonClass I] [Fintype J]
    [MeasurableSingletonClass J] [IsFiniteMeasure μI] [IsFiniteMeasure μJ],
    ϕ ≠ 0 → (∀ i, 0 < p i) → (∀ j, 0 < P j) → (∀ i, 0 < Y i) → (∀ j, 0 < E j) →
    (TradeEquations μI μJ K ϕ p P Y E X ↔
      (∀ j, P j ^ (-ϕ) = ∑ i, μI.real {i} * (K i j * p i ^ (-ϕ))) ∧
      X = sales K ϕ p P E ∧ (∀ i, Y i = ∑ j, μJ.real {j} * X i j)) :=
  @tradeEquations_iff_weighted_sums

example : ∀ {I : Type u} {J : Type v} [MeasurableSpace I] [MeasurableSpace J]
    {K : TradeKernel I J} {ϕ : ℝ} {p Y : I → ℝ} {P E : J → ℝ} {X : I → J → ℝ}
    [Fintype I] [MeasurableSingletonClass I] [Fintype J] [MeasurableSingletonClass J],
    ϕ ≠ 0 → (∀ i, 0 < p i) → (∀ j, 0 < P j) → (∀ i, 0 < Y i) → (∀ j, 0 < E j) →
    (TradeEquations Measure.count Measure.count K ϕ p P Y E X ↔
      (∀ j, P j ^ (-ϕ) = ∑ i, (K i j * p i ^ (-ϕ))) ∧
      X = sales K ϕ p P E ∧ (∀ i, Y i = ∑ j, X i j)) :=
  @tradeEquations_iff_sums

end MathEconLibTest.Spatial.Gravity.Compatibility
