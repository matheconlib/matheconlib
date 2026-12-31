/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

import MathEconLibExamples

/-! Named regression pins through the examples umbrella. -/

-- These named checks are private to the test module.
set_option linter.privateModule false

namespace MathEconLibTest.Production.RecoveryExamples

open Set MathEconLib MathEconLib.Production MathEconLib.Production.RichPrices
open scoped BigOperators

open MathEconLibExamples.Production.Recovery

theorem pin_capacity_admissible (u : Fin 2 → ℝ) :
    (capacity u).Nonempty ∧ IsClosed (capacity u) ∧ Convex ℝ (capacity u) ∧
      IsLowerSet (capacity u) ∧ RecessionCondition (capacity u) := by
  apply MathEconLibExamples.Production.Recovery.capacity_admissible

theorem pin_rich_capacity_recovery (u : Fin 2 → ℝ) :
    capacity u = observedHull
      (fun p : positivePrices 2 => dotProductBilin ℝ ℝ p.val)
      (fun p => p.val ⬝ᵥ u) := by
  apply MathEconLibExamples.Production.Recovery.rich_capacity_recovery

local notation "priceSimplex" =>
  Set.range (fun p : Convexity.StdSimplex ℝ (Fin 2) ↦
    (Convexity.StdSimplex.weights p : Fin 2 → ℝ))

theorem pin_price_simplex_closed_and_contains_endpoints :
    IsClosed priceSimplex ∧
      (![1, 0] : Fin 2 → ℝ) ∈ priceSimplex ∧
      (![0, 1] : Fin 2 → ℝ) ∈ priceSimplex :=
  MathEconLibExamples.Production.Recovery.price_simplex_closed_and_contains_endpoints

theorem pin_closed_simplex_capacity_recovery (u : Fin 2 → ℝ) :
    capacity u = observedHull
      (fun p : priceSimplex ↦ dotProductBilin ℝ ℝ p.val)
      (fun p ↦ p.val ⬝ᵥ u) :=
  MathEconLibExamples.Production.Recovery.closed_simplex_capacity_recovery u

theorem pin_sparse_counterfactual_control :
    profit (capacity ![1, 0]) ![1, 1] = 1 ∧
    profit (capacity ![0, 1]) ![1, 1] = 1 ∧
    profit (capacity ![1, 0]) ![2, 1] = 2 ∧
    profit (capacity ![0, 1]) ![2, 1] = 1 := by
  apply MathEconLibExamples.Production.Recovery.sparse_counterfactual_control

theorem pin_finite_counterfactual :
    ∃ Y : Set (Fin 2 → ℝ), Y.Nonempty ∧ IsClosed Y ∧ Convex ℝ Y ∧ IsLowerSet Y ∧
      BddAbove Y ∧
      AttainsReports (fun _ : Unit => dotProductBilin ℝ ℝ ![1, 1]) (fun _ => 1) Y ∧
      ![1, 0] ∈ Firm.profitMaximizers (dotProductBilin ℝ ℝ ![2, 1]) Y ∧
      dotProductBilin ℝ ℝ ![2, 1] (![1, 0] : Fin 2 → ℝ) = 2 := by
  apply MathEconLibExamples.Production.Recovery.finite_counterfactual

end MathEconLibTest.Production.RecoveryExamples
