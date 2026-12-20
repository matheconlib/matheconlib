/-
Copyright (c) 2026 Bradford Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bradford Cowgill
-/
module

public import MathEconLib

/-!
# Public-import checks for optimal buyer-offer gains

The menu is fixed across buyer values. The last application leaves both best-response
selections arbitrary, with optimality required only almost everywhere.
-/

open MeasureTheory ProbabilityTheory Set
open MathEconLib MathEconLib.BilateralTrade MathEconLib.BilateralTrade.BuyerOffer

variable {costLaw valueLaw : ValueDistribution} {m c₁ c₂ : ℝ} {menu : Set ℝ}
  {σ σL σH : ℝ → Offer}

example (hlower : ∀ᵐ c ∂(costLaw : Measure ℝ), m ≤ c) (v : ℝ) (o : Offer) :
    profit costLaw v o ≤ gains costLaw v o :=
  profit_le_gains hlower v o

example (hlower : ∀ᵐ c ∂(costLaw : Measure ℝ), m ≤ c) (v : ℝ) (o : Offer) :
    gains costLaw v o ≤ BuyerOffer.firstBestGains costLaw v :=
  gains_le_firstBestGains hlower v o

example {x y p q : ℝ} (hxy : x < y)
    (hx : IsBestResponse costLaw menu x (some p)) (hy : IsBestResponse costLaw menu y (some q))
    (hp : 0 < cdf (costLaw : Measure ℝ) p) : p ≤ q :=
  price_le_of_isBestResponse hxy hx hy hp

example {s : Set ℝ} (hlower : ∀ᵐ c ∂(costLaw : Measure ℝ), m ≤ c)
    (h : ∀ v ∈ s, IsBestResponse costLaw menu v (σ v)) :
    MonotoneOn (fun v ↦ gains costLaw v (σ v)) s :=
  monotoneOn_gains_of_isBestResponse hlower h

example (hlower : ∀ᵐ c ∂(costLaw : Measure ℝ), m ≤ c)
    (h : ∀ᵐ v ∂(valueLaw : Measure ℝ), IsBestResponse costLaw menu v (σ v))
    (hi : Integrable (BuyerOffer.firstBestGains costLaw) (valueLaw : Measure ℝ)) :
    Integrable (fun v ↦ gains costLaw v (σ v)) (valueLaw : Measure ℝ) :=
  integrable_gains_of_isBestResponse hlower h hi

example (hc : c₁ < c₂) (hcost : ∀ᵐ c ∂(costLaw : Measure ℝ), c = c₁ ∨ c = c₂)
    (hL : ∀ᵐ v ∂(valueLaw : Measure ℝ), IsBestResponse costLaw (Ici c₁) v (σL v))
    (hH : ∀ᵐ v ∂(valueLaw : Measure ℝ), IsBestResponse costLaw (Ici c₂) v (σH v))
    (h₀ : Integrable (BuyerOffer.firstBestGains costLaw) (valueLaw : Measure ℝ)) :
    2 / 3 * ∫ v, BuyerOffer.firstBestGains costLaw v ∂(valueLaw : Measure ℝ) ≤
      max (∫ v, gains costLaw v (σL v) ∂(valueLaw : Measure ℝ))
        (∫ v, gains costLaw v (σH v) ∂(valueLaw : Measure ℝ)) :=
  two_thirds_of_integrable_firstBestGains valueLaw hc hcost hL hH h₀
