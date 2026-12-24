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
`c₂` names a low price and misses the seller with cost `c₂`. The reserve `c₂` rules this out. It
can lose instead the trade with the seller of cost `c₁` when `c₁ < v ≤ c₂`. A buyer with
`c₁ < v < c₂` stays out. At `v = c₂` she is indifferent between naming `c₂` and staying out, so
the loss at this endpoint depends on how she breaks the tie. A buyer who names the low price does
so because it is at least as profitable, which makes the trade she keeps worth at least as much as
the trade she gives up. Counting the reserve `c₁` twice and the reserve `c₂` once therefore covers
twice the first best at every value (`two_mul_firstBestGains_le`), and integrating over the
buyer's value gives the theorem.

## Main statements

* `BuyerOffer.cdf_of_ae_eq_or_eq`, `BuyerOffer.gains_some_of_ae_eq_or_eq`,
  `BuyerOffer.firstBestGains_of_ae_eq_or_eq`: the acceptance probability, the realized gains and
  the first-best gains against a two-cost seller, in terms of the masses of the two costs.
* `BuyerOffer.two_mul_firstBestGains_le_of_menus`: the pointwise bound for two menus. The
  low menu contains both costs, and the high menu has minimum `c₂`.
* `BuyerOffer.two_mul_firstBestGains_le`: the specialization to reserves.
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
common price menu obtains more than `0.668` of the first best. The statements assume the
specified best responses exist.

## References

Saurav Bellam (2026), *Improved Welfare Bounds for Buyer-Offering with a Reserve in Bilateral
Trade*, Theorem 1 (§3.1) and Appendix G, Definition 4.
[arXiv:2612.03036](https://arxiv.org/abs/2612.03036).
The paper assumes nonnegative costs and values with finite means.
The statements here assume neither.

The reserve results build on Saurav Bellam's port of `Brproofs/A3.lean` and
`Brproofs/TwoThirds.lean` from the paper's ancillary files. The menu inequality below uses
a profit comparison at the two cost prices.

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

/-! ### The two-thirds bound -/

/-- At each buyer value, twice the low-menu gains plus the high-menu gains cover twice the
first best. The low menu admits both cost prices and the high menu has minimum `c₂`. The
comparison covers all optimal offers, including staying out. -/
theorem two_mul_firstBestGains_le_of_menus
    (hc : c₁ < c₂) (hcost : ∀ᵐ c ∂(costLaw : Measure ℝ), c = c₁ ∨ c = c₂)
    (v : ℝ) {oL oH : Offer} {lowMenu highMenu : Set ℝ}
    (hl₁ : c₁ ∈ lowMenu) (hl₂ : c₂ ∈ lowMenu) (hmin : IsLeast highMenu c₂)
    (hL : IsBestResponse costLaw lowMenu v oL) (hH : IsBestResponse costLaw highMenu v oH) :
    2 * firstBestGains costLaw v ≤ 2 * gains costLaw v oL + gains costLaw v oH := by
  have hlow : ∀ᵐ c ∂(costLaw : Measure ℝ), c₁ ≤ c := by
    filter_upwards [hcost] with c hc'
    rcases hc' with rfl | rfl
    · exact le_rfl
    · exact hc.le
  have hfull : cdf (costLaw : Measure ℝ) c₂ = 1 := by
    have hmem : Iic c₂ ∈ ae (costLaw : Measure ℝ) := by
      filter_upwards [hcost] with c hc'
      exact hc'.elim (fun e ↦ mem_Iic.2 (e.le.trans hc.le)) (fun e ↦ mem_Iic.2 e.le)
    rw [cdf_eq_real, measureReal_def, (mem_ae_iff_prob_eq_one measurableSet_Iic).1 hmem,
      ENNReal.toReal_one]
  have h₁ := (hL.profit_some_le hl₁).trans (profit_le_gains hlow v oL)
  rw [cdf_of_ae_eq_or_eq hc.ne hcost, ite_eq_left le_rfl, ite_eq_right hc.not_ge, add_zero,
    mul_comm] at h₁
  have h₀ := hL.profit_nonneg.trans (profit_le_gains hlow v oL)
  have hbase : (costLaw : Measure ℝ).real {c₁} * max (v - c₁) 0 ≤ gains costLaw v oL := by
    rw [mul_max_of_nonneg _ _ measureReal_nonneg, mul_zero]
    exact max_le h₁ h₀
  rw [firstBestGains_of_ae_eq_or_eq hc.ne hcost]
  rcases le_or_gt v c₂ with h | h
  · rw [max_eq_right (sub_nonpos.2 h), mul_zero, add_zero]
    linarith [hH.profit_nonneg.trans (profit_le_gains hlow v oH)]
  · have h₂ := (hL.profit_some_le hl₂).trans (profit_le_gains hlow v oL)
    have hH₂ := hH.profit_some_le hmin.1
    rw [hfull, mul_one] at h₂ hH₂
    rw [max_eq_left (sub_nonneg.2 (hc.trans h).le), max_eq_left (sub_nonneg.2 h.le)]
    have hother : (costLaw : Measure ℝ).real {c₂} * (v - c₂) ≤ gains costLaw v oL :=
      (mul_le_of_le_one_left (sub_nonneg.2 h.le) measureReal_le_one).trans h₂
    cases oH with
    | none =>
      rw [profit_none] at hH₂
      linarith
    | some p =>
      have hp : c₂ ≤ p := hmin.2 (Offer.some_mem_allowed.1 hH.mem_allowed)
      rw [gains_some_of_ae_eq_or_eq hc.ne hcost, ite_eq_left (hc.le.trans hp), ite_eq_left hp]
      linarith

/-- **Bellam (2026), Theorem 1, at one value of the buyer.** Against a two-cost seller, twice the
gains under the reserve `c₁` plus the gains under the reserve `c₂` cover twice the first-best
gains, for all best responses `oL` and `oH` under the two reserves. -/
theorem two_mul_firstBestGains_le (hc : c₁ < c₂)
    (hcost : ∀ᵐ c ∂(costLaw : Measure ℝ), c = c₁ ∨ c = c₂) (v : ℝ) {oL oH : Offer}
    (hL : IsBestResponse costLaw (Ici c₁) v oL) (hH : IsBestResponse costLaw (Ici c₂) v oH) :
    2 * firstBestGains costLaw v ≤ 2 * gains costLaw v oL + gains costLaw v oH :=
  two_mul_firstBestGains_le_of_menus hc hcost v self_mem_Ici (mem_Ici.2 hc.le)
    isLeast_Ici hL hH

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
