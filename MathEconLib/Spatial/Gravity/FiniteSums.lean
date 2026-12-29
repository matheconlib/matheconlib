/-
Copyright (c) 2026 Feng Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Feng Lin
-/
module

public import MathEconLib.Spatial.Gravity.TradeEquations
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Trade equations with finitely many locations

With finitely many origins and destinations, each measurable and of finite mass, the integrals in
`TradeEquations` are sums. Here `μI.real {i}` is the mass of location `i`, and likewise for
destinations. Under counting measure every location has mass one. The numbers of origins and
destinations may differ.
-/

@[expose] public section

open MeasureTheory

namespace MathEconLib.Spatial.Gravity

variable {I J : Type*} [MeasurableSpace I] [MeasurableSpace J]
variable {μI : Measure I} {μJ : Measure J} {K : TradeKernel I J} {ϕ : ℝ}
  {p Y : I → ℝ} {P E : J → ℝ} {X : I → J → ℝ}

/-- At a nonzero elasticity and positive prices, incomes, and expenditures, and with finitely many
origins and destinations, each measurable and of finite mass, the integrals in the trade equations
are sums weighted by the mass of each location. -/
theorem tradeEquations_iff_weighted_sums [Fintype I] [MeasurableSingletonClass I]
    [Fintype J] [MeasurableSingletonClass J] [IsFiniteMeasure μI] [IsFiniteMeasure μJ]
    (hϕ : ϕ ≠ 0) (hp : ∀ i, 0 < p i) (hP : ∀ j, 0 < P j)
    (hY : ∀ i, 0 < Y i) (hE : ∀ j, 0 < E j) :
    TradeEquations μI μJ K ϕ p P Y E X ↔
      (∀ j, P j ^ (-ϕ) = ∑ i, μI.real {i} * (K i j * p i ^ (-ϕ))) ∧
      X = sales K ϕ p P E ∧ (∀ i, Y i = ∑ j, μJ.real {j} * X i j) := by
  have hb (j : J) : (∫ i, (K i j * p i ^ (-ϕ)) ∂μI) =
      ∑ i, μI.real {i} * (K i j * p i ^ (-ϕ)) := by
    simpa only [smul_eq_mul] using
      integral_fintype (μ := μI) (f := fun i => (K i j * p i ^ (-ϕ))) Integrable.of_finite
  have hy (i : I) : (∫ j, X i j ∂μJ) = ∑ j, μJ.real {j} * X i j := by
    simpa only [smul_eq_mul] using integral_fintype (μ := μJ) (f := X i) Integrable.of_finite
  constructor
  · intro h
    exact ⟨fun j => (h.price_index j).trans (hb j), h.demand, fun i => (h.income i).trans (hy i)⟩
  · rintro ⟨a, b, c⟩
    exact ⟨hϕ, hp, hP, hY, hE, measurable_of_finite _, measurable_of_finite _,
      measurable_of_finite _, measurable_of_finite _, fun j => (a j).trans (hb j).symm, b,
      fun i => (c i).trans (hy i).symm⟩

/-- Counting measure is the case in which every location has mass one, so the integrals are ordinary
sums. -/
theorem tradeEquations_iff_sums [Fintype I] [MeasurableSingletonClass I]
    [Fintype J] [MeasurableSingletonClass J]
    (hϕ : ϕ ≠ 0) (hp : ∀ i, 0 < p i) (hP : ∀ j, 0 < P j)
    (hY : ∀ i, 0 < Y i) (hE : ∀ j, 0 < E j) :
    TradeEquations Measure.count Measure.count K ϕ p P Y E X ↔
      (∀ j, P j ^ (-ϕ) = ∑ i, (K i j * p i ^ (-ϕ))) ∧
      X = sales K ϕ p P E ∧ (∀ i, Y i = ∑ j, X i j) := by
  rw [tradeEquations_iff_weighted_sums hϕ hp hP hY hE]
  simp [Measure.real]

end MathEconLib.Spatial.Gravity
