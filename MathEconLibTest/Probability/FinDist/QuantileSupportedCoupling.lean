/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Probability.FinDist.QuantileCoupling
public import MathEconLib.Probability.FinDist.SupportedCoupling

/-! # Quantile witnesses for ordered couplings -/

open MathEconLib MathEconLib.Probability MeasureTheory

/-- On a finite linear order, whenever an ordered coupling exists, the quantile coupling is one. -/
example {α : Type*} [Fintype α] [LinearOrder α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p q : FinDist α)
    (h : ∃ γ : FinDist (α × α), γ.map Prod.fst = p ∧ γ.map Prod.snd = q ∧
      ∀ a b, 0 < γ (a, b) → a ≤ b) :
    (p.quantileCoupling q).map Prod.fst = p ∧ (p.quantileCoupling q).map Prod.snd = q ∧
      ∀ a b, 0 < p.quantileCoupling q (a, b) → a ≤ b := by
  refine ⟨p.quantileCoupling_fst q, p.quantileCoupling_snd q, ?_⟩
  exact (p.expect_le_iff_quantileCoupling_ordered q).mp
    (FinDist.stochasticLE_toMeasure_iff_expect_le.mp
      (FinDist.stochasticLE_toMeasure_iff_exists_coupling.mpr h))
