/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

import MathEconLib

/-! # Public signatures for production restrictions and disposal -/

-- These named checks are private to the test module.
set_option linter.privateModule false

namespace MathEconLibTest.Production.TechnologyAPI

open MathEconLib MathEconLib.Production

theorem returns_equivalence {E : Type*} [AddCommGroup E] [Module ℝ E] {Y : Set E} :
    Technology.Additive Y ∧ Technology.NonincreasingReturns Y ↔
      Convex ℝ Y ∧ Technology.ConstantReturns Y :=
  Technology.additive_nonincreasingReturns_iff_convex_constantReturns

theorem scale_down {E : Type*} [AddCommGroup E] [Module ℝ E] {Y : Set E} :
    Technology.NonincreasingReturns Y ↔
      ∀ ⦃y⦄, y ∈ Y → ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ 1 → t • y ∈ Y :=
  Technology.nonincreasingReturns_iff

theorem zero_profit {E : Type*} [AddCommGroup E] [Module ℝ E] {Y : Set E}
    (hz : Technology.Inaction Y) (hu : Technology.NondecreasingReturns Y)
    {q : E →ₗ[ℝ] ℝ} {v : ℝ} (hv : Firm.AttainsProfit q Y v) : v = 0 :=
  Technology.attained_profit_eq_zero hz hu hv

theorem profit_domain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Set E} {p : E →L[ℝ] ℝ} :
    p ∈ profitDomain Y ↔ ∃ b : ℝ, ∀ y ∈ Y, p y ≤ b := mem_profitDomain_iff

theorem disposal_directions {E T : Type*} [AddCommGroup E] [Module ℝ E]
    (p : T → E →ₗ[ℝ] ℝ) (v : T → ℝ) (D : Set E)
    (hne : (observedHull p v).Nonempty) :
    AdmitsDisposal (observedHull p v) D ↔ ∀ i, ∀ d ∈ D, 0 ≤ p i d :=
  admitsDisposal_observedHull_iff p v D hne

theorem technology_disposal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y D : Set E} (hY : Y.Nonempty) (hc : IsClosed Y) (hv : Convex ℝ Y) :
    AdmitsDisposal Y D ↔ ∀ p ∈ profitDomain Y, ∀ d ∈ D, 0 ≤ p d :=
  admitsDisposal_iff_nonneg_of_mem_profitDomain hY hc hv

theorem free_disposal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [PartialOrder E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E]
    {Y : Set E} (hY : Y.Nonempty) (hc : IsClosed Y) (hv : Convex ℝ Y) :
    IsLowerSet Y ↔ ∀ p ∈ profitDomain Y, Monotone p :=
  isLowerSet_iff_monotone_of_mem_profitDomain hY hc hv

end MathEconLibTest.Production.TechnologyAPI
