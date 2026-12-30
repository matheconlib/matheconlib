/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

import MathEconLibExamples

/-! # Capacity applications through the examples umbrella -/

-- These named checks are private to the test module.
set_option linter.privateModule false

namespace MathEconLibTest.Production.Capacity

open MathEconLib MathEconLib.Production MathEconLibExamples.Production.Capacity

theorem zero_capacity_profit :
    Firm.AttainsProfit price (technology (K := 0) le_rfl).val 0 := attainsProfit le_rfl

theorem zero_capacity_additive : Technology.Additive (technology (K := 0) le_rfl).val :=
  additive_zero

theorem zero_capacity_constant :
    Technology.ConstantReturns (technology (K := 0) le_rfl).val := constantReturns_zero

theorem positive_capacity_not_additive {K : ℝ} (hK : 0 < K) :
    ¬ Technology.Additive (technology hK.le).val := not_additive hK

theorem sparse_bound_control {K : ℝ} (hK : 0 ≤ K) :
    (1, -1) ∈ observedHull (fun _ : Unit ↦ price) (fun _ ↦ K) ∧
      (1, -1) ∉ (technology hK).val := single_price_bound_not_identifying hK

theorem full_bound_recovery {K : ℝ} (hK : 0 ≤ K) :
    (technology hK).val = observedHull
      (fun b : ValidPriceBound (technology hK).val ↦ b.val.1.toLinearMap) (fun b ↦ b.val.2) :=
  eq_observedHull hK

end MathEconLibTest.Production.Capacity
