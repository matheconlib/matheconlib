/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

import MathEconLib.AssetMarket.Pricing
import MathEconLibExamples.AssetMarket.Pricing

/-!
# Checks for state prices and both finite fundamental theorems

The law of one price and price on the marketed subspace allow arbitrary states.
The finite-state checks include examples distinguishing two kinds of arbitrage.
-/

open MathEconLib AssetMarket Matrix

namespace MathEconLibTest.AssetMarket.Pricing

variable {A Ω : Type*} [Fintype A] (M : Market A Ω)

example : M.LawOfOnePrice ↔ LinearMap.ker M.delivery ≤ LinearMap.ker M.cost :=
  M.lawOfOnePrice_iff_ker_le

example : M.LawOfOnePrice ↔
    ∃! π : M.marketed →ₗ[ℝ] ℝ, ∀ θ, M.cost θ = π (M.delivery.rangeRestrict θ) :=
  M.lawOfOnePrice_iff_existsUnique_price

example : M.NoArbitrage → M.LawOfOnePrice := Market.NoArbitrage.lawOfOnePrice

variable [Fintype Ω]

example (q : Ω → ℝ) : M.IsStatePrice q ↔ M.payoffᵀ *ᵥ q = M.price :=
  M.isStatePrice_iff_transpose_mulVec_eq q

example : M.NoArbitrage ↔ ∃ q, (∀ ω, 0 < q ω) ∧ M.IsStatePrice q :=
  M.noArbitrage_iff_exists_pos_isStatePrice

example (h : ∃ q, (∀ ω, 0 < q ω) ∧ M.IsStatePrice q) (y : Ω → ℝ) :
    y ∈ M.marketed ↔ ∀ p q, (∀ ω, 0 < p ω) → M.IsStatePrice p →
      (∀ ω, 0 < q ω) → M.IsStatePrice q → p ⬝ᵥ y = q ⬝ᵥ y :=
  M.mem_marketed_iff_forall_pos_isStatePrice_eq h y

example (h : M.NoArbitrage) :
    M.IsComplete ↔ ∃! q, (∀ ω, 0 < q ω) ∧ M.IsStatePrice q :=
  M.isComplete_iff_existsUnique_pos_isStatePrice h

example [DecidableEq Ω] (q : Ω → ℝ) (h : M.IsStatePrice q) (θ : A → ℝ)
    (ω : Ω) (he : M.delivery θ = Pi.single ω 1) : M.cost θ = q ω :=
  h.cost_eq_of_delivery_single he

open MathEconLib.Examples.DatedGains

example : free.LawOfOnePrice ∧ ¬free.NoArbitrage :=
  ⟨free_lawOfOnePrice, fun h ↦ h ⟨_, free_arbitrage⟩⟩

example : ¬copies.NoArbitrage ∧ ¬copies.LawOfOnePrice ∧
    copies.cost ![1, -1] = -1 ∧ copies.delivery ![1, -1] = 0 :=
  ⟨fun h ↦ h ⟨_, copies_arbitrage⟩, copies_not_lawOfOnePrice, copies_profit, copies_delivery⟩

end MathEconLibTest.AssetMarket.Pricing
