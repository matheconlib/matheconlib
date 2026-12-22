/-
Copyright (c) 2026 Bradford Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bradford Cowgill
-/
module

public import MathEconLib

/-!
# Public-import checks for two-cost price menus

The specialization uses unrestricted prices for the low menu and a single posted price for
the high menu. The buyer may stay out under either menu.
-/

open MeasureTheory Set
open MathEconLib MathEconLib.BilateralTrade MathEconLib.BilateralTrade.BuyerOffer

variable {costLaw : ValueDistribution} {c₁ c₂ : ℝ}

example {lowMenu highMenu : Set ℝ} {oL oH : Offer}
    (hc : c₁ < c₂) (hcost : ∀ᵐ c ∂(costLaw : Measure ℝ), c = c₁ ∨ c = c₂)
    (v : ℝ) (hl₁ : c₁ ∈ lowMenu) (hl₂ : c₂ ∈ lowMenu) (hmin : IsLeast highMenu c₂)
    (hL : IsBestResponse costLaw lowMenu v oL) (hH : IsBestResponse costLaw highMenu v oH) :
    2 * BuyerOffer.firstBestGains costLaw v ≤ 2 * gains costLaw v oL + gains costLaw v oH :=
  two_mul_firstBestGains_le_of_menus hc hcost v hl₁ hl₂ hmin hL hH

/-- A buyer may offer any price in the low menu but only the high cost in the other menu. -/
example {oL oH : Offer} (hc : c₁ < c₂)
    (hcost : ∀ᵐ c ∂(costLaw : Measure ℝ), c = c₁ ∨ c = c₂) (v : ℝ)
    (hL : IsBestResponse costLaw univ v oL) (hH : IsBestResponse costLaw {c₂} v oH) :
    2 * BuyerOffer.firstBestGains costLaw v ≤ 2 * gains costLaw v oL + gains costLaw v oH :=
  two_mul_firstBestGains_le_of_menus hc hcost v (mem_univ _) (mem_univ _)
    ⟨mem_singleton _, fun _ h ↦ (mem_singleton_iff.mp h).ge⟩ hL hH
