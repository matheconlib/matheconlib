/-
Copyright (c) 2026 Saurav Bellam, Bradford Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Saurav Bellam, Bradford Cowgill
-/
module

public import MathEconLib.Mechanism.BilateralTrade.OptimalGains
import Mathlib.Tactic.Linarith

/-!
# Two-cost sellers: a reserve obtains two thirds of the first-best gains from trade

Suppose the seller's cost takes two values `c₁ < c₂`. In buyer-offering with a reserve, the buyer
stays out or names a price at or above the reserve, and the seller accepts when the price covers
his cost. Then the better of the two reserves `c₁` and `c₂` obtains at least two thirds of the
first-best expected gains from trade (Bellam 2026, Theorem 1). The buyer's value may have any law
under which the first-best gains and the gains under each reserve are integrable. The offers may
be any selection that is a best response for almost every value under that law. Both conditions
are spelled out under "Assumptions" below.

The reserve `c₁` restricts nothing that matters. It loses only when a buyer with a value above
`c₂` names a low price and misses the seller with cost `c₂`. The reserve `c₂` rules this out, and
loses instead the trades of the buyers whose values lie between the two costs. A buyer who names
the low price does so because it is at least as profitable, which makes the trade she keeps worth
at least as much as the trade she gives up. Counting the reserve `c₁` twice and the reserve `c₂`
once therefore covers twice the first best at every value (`two_mul_firstBestGains_le`), and
integrating over the buyer's value gives the theorem.

## Main statements

* `BuyerOffer.cdf_of_ae_eq_or_eq`, `BuyerOffer.gains_some_of_ae_eq_or_eq`,
  `BuyerOffer.firstBestGains_of_ae_eq_or_eq`: the acceptance probability, the realized gains and
  the first-best gains against a two-cost seller, in terms of the masses of the two costs.
* `BuyerOffer.two_mul_firstBestGains_le`: the inequality at one value of the buyer.
* `BuyerOffer.two_mul_integral_firstBestGains_le`: the same inequality in expectation. A reserve
  equal to `c₁` with probability `2 / 3` and to `c₂` with probability `1 / 3` obtains two thirds
  of the first best.
* `BuyerOffer.two_thirds_mul_firstBestGains_le_max`: the better of the two reserves obtains two
  thirds of the first best. The maximum is taken after integrating, so one reserve chosen in
  advance delivers the guarantee.
* `BuyerOffer.two_thirds_of_integrable_firstBestGains`: the same guarantee assuming only
  integrability of the first-best gains on the buyer side.

## Assumptions

"Two costs" is the almost-sure statement `∀ᵐ c ∂costLaw, c = c₁ ∨ c = c₂`. Either cost may have
mass zero. Such a law makes the integrands of `gains` and `firstBestGains` integrable, so on the
cost side these integrals are the expectations they are named after.

The inequality at one value needs nothing else. In particular costs and values may be negative.

The integrated statements take a best response for almost every value under the buyer's law, one
selection `σL` under the reserve `c₁` and one selection `σH` under the reserve `c₂`. The first two
results assume integrability of the benchmark and both selections' gains. The final
corollary derives integrability of both selections' gains from that of the benchmark using
`integrable_gains_of_isBestResponse`.

## Scope

Theorem 1 of the source also states that the constant `2 / 3` cannot be improved. That part is not
formalized here. `MathEconLibExamples/Mechanism/BuyerOffer.lean` checks one instance on which no
reserve obtains more than `0.668` of the first best. The existence of a best response is not
addressed either: the statements are about the best responses they are given.

## References

Saurav Bellam (2026), *Improved Welfare Bounds for Buyer-Offering with a Reserve in Bilateral
Trade*, Theorem 1 (Section 3.1). [arXiv:2612.03036](https://arxiv.org/abs/2612.03036). The paper
assumes nonnegative costs and values with finite means. The statements here assume neither.

The proofs port `Brproofs/A3.lean` and `Brproofs/TwoThirds.lean` from the ancillary files of that
paper, by the same author. There the seller has two types with given weights, and every buyer
value has a best response.

## Tags

bilateral trade, reserve price, gains from trade, approximation guarantee
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace MathEconLib.BilateralTrade.BuyerOffer

variable {costLaw : ValueDistribution} {c₁ c₂ : ℝ}

/-! ### Two-cost sellers -/

/-- Integration against a law concentrated on two points. -/
private theorem integral_eq_of_ae_eq_or_eq (hc : c₁ ≠ c₂)
    (hcost : ∀ᵐ c ∂(costLaw : Measure ℝ), c = c₁ ∨ c = c₂) (g : ℝ → ℝ) :
    ∫ c, g c ∂(costLaw : Measure ℝ) =
      (costLaw : Measure ℝ).real {c₁} * g c₁ + (costLaw : Measure ℝ).real {c₂} * g c₂ := by
  have hmem : ∀ᵐ c ∂(costLaw : Measure ℝ), c ∈ ({c₁} ∪ {c₂} : Set ℝ) := by
    filter_upwards [hcost] with c hc using hc
  calc ∫ c, g c ∂(costLaw : Measure ℝ)
      = ∫ c in {c₁} ∪ {c₂}, g c ∂(costLaw : Measure ℝ) := by
        rw [Measure.restrict_eq_self_of_ae_mem hmem]
    _ = (costLaw : Measure ℝ).real {c₁} * g c₁ + (costLaw : Measure ℝ).real {c₂} * g c₂ := by
        rw [setIntegral_union (disjoint_singleton.2 hc) (measurableSet_singleton c₂)
          integrableOn_singleton integrableOn_singleton, integral_singleton, integral_singleton,
          smul_eq_mul, smul_eq_mul]

/-- Against a two-cost seller, a price is accepted with the total mass of the costs it covers. -/
theorem cdf_of_ae_eq_or_eq (hc : c₁ ≠ c₂)
    (hcost : ∀ᵐ c ∂(costLaw : Measure ℝ), c = c₁ ∨ c = c₂) (p : ℝ) :
    cdf (costLaw : Measure ℝ) p =
      (if c₁ ≤ p then (costLaw : Measure ℝ).real {c₁} else 0) +
        if c₂ ≤ p then (costLaw : Measure ℝ).real {c₂} else 0 := by
  rw [cdf_eq_real, ← integral_indicator_one measurableSet_Iic,
    integral_eq_of_ae_eq_or_eq hc hcost]
  simp [indicator_apply]

/-- Against a two-cost seller, the gains from naming the price `p` are the gains from trading with
the costs that `p` covers. -/
theorem gains_some_of_ae_eq_or_eq (hc : c₁ ≠ c₂)
    (hcost : ∀ᵐ c ∂(costLaw : Measure ℝ), c = c₁ ∨ c = c₂) (v p : ℝ) :
    gains costLaw v (some p) =
      (if c₁ ≤ p then (costLaw : Measure ℝ).real {c₁} * (v - c₁) else 0) +
        if c₂ ≤ p then (costLaw : Measure ℝ).real {c₂} * (v - c₂) else 0 := by
  rw [gains_some, ← integral_indicator measurableSet_Iic, integral_eq_of_ae_eq_or_eq hc hcost]
  simp [indicator_apply]

/-- Against a two-cost seller, the first best trades with each cost below the buyer's value. -/
theorem firstBestGains_of_ae_eq_or_eq (hc : c₁ ≠ c₂)
    (hcost : ∀ᵐ c ∂(costLaw : Measure ℝ), c = c₁ ∨ c = c₂) (v : ℝ) :
    firstBestGains costLaw v =
      (costLaw : Measure ℝ).real {c₁} * max (v - c₁) 0 +
        (costLaw : Measure ℝ).real {c₂} * max (v - c₂) 0 :=
  integral_eq_of_ae_eq_or_eq hc hcost _

/-- The profit and the gains of an offer at or above the lower cost. It trades with neither cost,
with the lower cost only (and is then below the higher cost), or with both. Its profit is at most
that of the cheapest price which trades with the same costs. -/
private theorem profit_gains_cases (hc : c₁ < c₂)
    (hcost : ∀ᵐ c ∂(costLaw : Measure ℝ), c = c₁ ∨ c = c₂) (v : ℝ) {o : Offer}
    (ho : o ∈ Offer.allowed (Ici c₁)) :
    (profit costLaw v o = 0 ∧ gains costLaw v o = 0) ∨
      (profit costLaw v o ≤ (costLaw : Measure ℝ).real {c₁} * (v - c₁) ∧
        gains costLaw v o = (costLaw : Measure ℝ).real {c₁} * (v - c₁) ∧
        o ∉ Offer.allowed (Ici c₂)) ∨
      (profit costLaw v o ≤
          ((costLaw : Measure ℝ).real {c₁} + (costLaw : Measure ℝ).real {c₂}) * (v - c₂) ∧
        gains costLaw v o =
          (costLaw : Measure ℝ).real {c₁} * (v - c₁) +
            (costLaw : Measure ℝ).real {c₂} * (v - c₂)) := by
  have hf₁ : 0 ≤ (costLaw : Measure ℝ).real {c₁} := measureReal_nonneg
  have hf₂ : 0 ≤ (costLaw : Measure ℝ).real {c₂} := measureReal_nonneg
  cases o with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some p =>
    have hp : c₁ ≤ p := Offer.some_mem_allowed.1 ho
    rw [profit_some, cdf_of_ae_eq_or_eq hc.ne hcost, gains_some_of_ae_eq_or_eq hc.ne hcost,
      ite_eq_left hp, ite_eq_left hp]
    by_cases h : c₂ ≤ p
    · rw [ite_eq_left h, ite_eq_left h]
      refine Or.inr (Or.inr ⟨?_, rfl⟩)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left h v) (add_nonneg hf₁ hf₂)
    · rw [ite_eq_right h, ite_eq_right h, add_zero, add_zero]
      refine Or.inr (Or.inl ⟨?_, rfl, fun hmem ↦ h (Offer.some_mem_allowed.1 hmem)⟩)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left hp v) hf₁

/-! ### The two-thirds bound -/

/-- **Bellam (2026), Theorem 1, at one value of the buyer.** Against a two-cost seller, twice the
gains under the reserve `c₁` plus the gains under the reserve `c₂` cover twice the first-best
gains, for all best responses `oL` and `oH` under the two reserves. -/
theorem two_mul_firstBestGains_le (hc : c₁ < c₂)
    (hcost : ∀ᵐ c ∂(costLaw : Measure ℝ), c = c₁ ∨ c = c₂) (v : ℝ) {oL oH : Offer}
    (hL : IsBestResponse costLaw (Ici c₁) v oL) (hH : IsBestResponse costLaw (Ici c₂) v oH) :
    2 * firstBestGains costLaw v ≤ 2 * gains costLaw v oL + gains costLaw v oH := by
  have hf₁ : 0 ≤ (costLaw : Measure ℝ).real {c₁} := measureReal_nonneg
  have hf₂ : 0 ≤ (costLaw : Measure ℝ).real {c₂} := measureReal_nonneg
  -- Staying out and the two costs themselves are offers that the best responses must beat.
  have hL₀ := hL.profit_nonneg
  have hL₁ := hL.profit_some_le (self_mem_Ici : c₁ ∈ Ici c₁)
  have hL₂ := hL.profit_some_le (mem_Ici.2 hc.le : c₂ ∈ Ici c₁)
  have hH₀ := hH.profit_nonneg
  have hH₂ := hH.profit_some_le (self_mem_Ici : c₂ ∈ Ici c₂)
  rw [cdf_of_ae_eq_or_eq hc.ne hcost, ite_eq_left le_rfl, ite_eq_right hc.not_ge, add_zero] at hL₁
  rw [cdf_of_ae_eq_or_eq hc.ne hcost, ite_eq_left hc.le, ite_eq_left le_rfl] at hL₂ hH₂
  -- The gains of the buyer with each cost have the sign of `v - c₁` and of `v - c₂`.
  have hle : (costLaw : Measure ℝ).real {c₁} * (v - c₂) ≤
      (costLaw : Measure ℝ).real {c₁} * (v - c₁) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left hc.le v) hf₁
  have hsign : (0 ≤ (costLaw : Measure ℝ).real {c₁} * (v - c₂) ∧
        0 ≤ (costLaw : Measure ℝ).real {c₂} * (v - c₂)) ∨
      ((costLaw : Measure ℝ).real {c₁} * (v - c₂) ≤ 0 ∧
        (costLaw : Measure ℝ).real {c₂} * (v - c₂) ≤ 0) := by
    rcases le_total c₂ v with h | h
    · exact Or.inl ⟨mul_nonneg hf₁ (sub_nonneg.2 h), mul_nonneg hf₂ (sub_nonneg.2 h)⟩
    · exact Or.inr ⟨mul_nonpos_of_nonneg_of_nonpos hf₁ (sub_nonpos.2 h),
        mul_nonpos_of_nonneg_of_nonpos hf₂ (sub_nonpos.2 h)⟩
  rw [firstBestGains_of_ae_eq_or_eq hc.ne hcost, mul_max_of_nonneg _ _ hf₁,
    mul_max_of_nonneg _ _ hf₂, mul_zero, mul_zero]
  have hmax₁ := max_cases ((costLaw : Measure ℝ).real {c₁} * (v - c₁)) 0
  have hmax₂ := max_cases ((costLaw : Measure ℝ).real {c₂} * (v - c₂)) 0
  -- Each best response trades with no cost, with the lower cost only, or with both.
  rcases profit_gains_cases hc hcost v hL.mem_allowed with
    ⟨hπL, hgL⟩ | ⟨hπL, hgL, -⟩ | ⟨hπL, hgL⟩ <;>
  rcases profit_gains_cases hc hcost v
      (Offer.allowed_mono (Ici_subset_Ici.2 hc.le) hH.mem_allowed) with
    ⟨hπH, hgH⟩ | ⟨-, -, hH'⟩ | ⟨hπH, hgH⟩ <;>
  first
  | exact absurd hH.mem_allowed hH'
  | rw [hgL, hgH]
    rcases hsign with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    rcases hmax₁ with ⟨e₁, -⟩ | ⟨e₁, -⟩ <;>
    rcases hmax₂ with ⟨e₂, -⟩ | ⟨e₂, -⟩ <;>
    rw [e₁, e₂] <;> linarith

variable (valueLaw : ValueDistribution) {σL σH : ℝ → Offer}

/-- **Bellam (2026), Theorem 1, in expectation.** Against a two-cost seller, twice the expected
gains under the reserve `c₁` plus the expected gains under the reserve `c₂` cover twice the
first-best expected gains. The offers `σL v` and `σH v` are best responses for almost every value
under the buyer's law. -/
theorem two_mul_integral_firstBestGains_le (hc : c₁ < c₂)
    (hcost : ∀ᵐ c ∂(costLaw : Measure ℝ), c = c₁ ∨ c = c₂)
    (hL : ∀ᵐ v ∂(valueLaw : Measure ℝ), IsBestResponse costLaw (Ici c₁) v (σL v))
    (hH : ∀ᵐ v ∂(valueLaw : Measure ℝ), IsBestResponse costLaw (Ici c₂) v (σH v))
    (h₀ : Integrable (firstBestGains costLaw) (valueLaw : Measure ℝ))
    (h₁ : Integrable (fun v ↦ gains costLaw v (σL v)) (valueLaw : Measure ℝ))
    (h₂ : Integrable (fun v ↦ gains costLaw v (σH v)) (valueLaw : Measure ℝ)) :
    2 * ∫ v, firstBestGains costLaw v ∂(valueLaw : Measure ℝ) ≤
      2 * ∫ v, gains costLaw v (σL v) ∂(valueLaw : Measure ℝ) +
        ∫ v, gains costLaw v (σH v) ∂(valueLaw : Measure ℝ) := by
  have key : ∫ v, 2 * firstBestGains costLaw v ∂(valueLaw : Measure ℝ) ≤
      ∫ v, (2 * gains costLaw v (σL v) + gains costLaw v (σH v)) ∂(valueLaw : Measure ℝ) := by
    refine integral_mono_ae (h₀.const_mul 2) ((h₁.const_mul 2).add h₂) ?_
    filter_upwards [hL, hH] with v hLv hHv using two_mul_firstBestGains_le hc hcost v hLv hHv
  rwa [integral_const_mul, integral_add (h₁.const_mul 2) h₂, integral_const_mul] at key

/-- **Bellam (2026), Theorem 1.** Against a two-cost seller, the better of the reserves `c₁` and
`c₂` obtains at least two thirds of the first-best expected gains from trade. The offers `σL v`
and `σH v` are best responses for almost every value under the buyer's law, so every tie-breaking
rule is covered. -/
theorem two_thirds_mul_firstBestGains_le_max (hc : c₁ < c₂)
    (hcost : ∀ᵐ c ∂(costLaw : Measure ℝ), c = c₁ ∨ c = c₂)
    (hL : ∀ᵐ v ∂(valueLaw : Measure ℝ), IsBestResponse costLaw (Ici c₁) v (σL v))
    (hH : ∀ᵐ v ∂(valueLaw : Measure ℝ), IsBestResponse costLaw (Ici c₂) v (σH v))
    (h₀ : Integrable (firstBestGains costLaw) (valueLaw : Measure ℝ))
    (h₁ : Integrable (fun v ↦ gains costLaw v (σL v)) (valueLaw : Measure ℝ))
    (h₂ : Integrable (fun v ↦ gains costLaw v (σH v)) (valueLaw : Measure ℝ)) :
    2 / 3 * ∫ v, firstBestGains costLaw v ∂(valueLaw : Measure ℝ) ≤
      max (∫ v, gains costLaw v (σL v) ∂(valueLaw : Measure ℝ))
        (∫ v, gains costLaw v (σH v) ∂(valueLaw : Measure ℝ)) := by
  have key := two_mul_integral_firstBestGains_le valueLaw hc hcost hL hH h₀ h₁ h₂
  have hmaxL := le_max_left (∫ v, gains costLaw v (σL v) ∂(valueLaw : Measure ℝ))
    (∫ v, gains costLaw v (σH v) ∂(valueLaw : Measure ℝ))
  have hmaxH := le_max_right (∫ v, gains costLaw v (σL v) ∂(valueLaw : Measure ℝ))
    (∫ v, gains costLaw v (σH v) ∂(valueLaw : Measure ℝ))
  linarith

/-- The better reserve obtains two thirds of the first best whenever the benchmark is integrable.
For both reserves, optimality almost everywhere suffices for integrability of realized gains. -/
theorem two_thirds_of_integrable_firstBestGains
    (hc : c₁ < c₂) (hcost : ∀ᵐ c ∂(costLaw : Measure ℝ), c = c₁ ∨ c = c₂)
    (hL : ∀ᵐ v ∂(valueLaw : Measure ℝ), IsBestResponse costLaw (Ici c₁) v (σL v))
    (hH : ∀ᵐ v ∂(valueLaw : Measure ℝ), IsBestResponse costLaw (Ici c₂) v (σH v))
    (h₀ : Integrable (firstBestGains costLaw) (valueLaw : Measure ℝ)) :
    2 / 3 * ∫ v, firstBestGains costLaw v ∂(valueLaw : Measure ℝ) ≤
      max (∫ v, gains costLaw v (σL v) ∂(valueLaw : Measure ℝ))
        (∫ v, gains costLaw v (σH v) ∂(valueLaw : Measure ℝ)) := by
  have hlower : ∀ᵐ c ∂(costLaw : Measure ℝ), c₁ ≤ c := by
    filter_upwards [hcost] with c hc'
    exact hc'.elim (fun e ↦ e.ge) (fun e ↦ hc.le.trans e.ge)
  exact two_thirds_mul_firstBestGains_le_max valueLaw hc hcost hL hH h₀
    (integrable_gains_of_isBestResponse hlower hL h₀)
    (integrable_gains_of_isBestResponse hlower hH h₀)

end MathEconLib.BilateralTrade.BuyerOffer
