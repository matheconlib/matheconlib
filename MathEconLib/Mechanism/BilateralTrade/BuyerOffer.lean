/-
Copyright (c) 2026 Saurav Bellam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Saurav Bellam
-/
module

public import MathEconLib.ValueDistribution.Basic
public import Mathlib.Probability.CDF

/-!
# Buyer's offers from a price menu in bilateral trade

A seller holds one indivisible unit and has a private cost `c`, drawn from `costLaw`. A buyer with
value `v` knows `costLaw` but not `c`. She faces the same cost law at every value, as in the model
with independent private types. The designer fixes a *menu* of allowed prices. The buyer either
stays out or names a price `p` from the menu. The seller accepts exactly when `c ≤ p`, and trade
then takes place at the price `p`. Accepting when `c ≤ p` and rejecting otherwise is a weakly
dominant strategy for the seller, with acceptance at equality. The same definitions cover a fixed
package sold as a whole for a single price, with `v` and `c` the total value and the total cost of
the package.

Familiar mechanisms are menus:

* the plain buyer's offer is `Set.univ`;
* buyer-offering with the reserve `r` is `Set.Ici r`;
* the fixed price `p` is `{p}`.

No names are introduced for these menus.

An offer is a *best response* at the value `v` if the menu allows it and no allowed offer gives
the buyer a higher expected profit. Nothing here selects among best responses: a theorem that
assumes `IsBestResponse` for the offers it is given covers every tie-breaking rule. Whether a best
response exists is a separate question, which this file does not address.

## Main definitions

* `BilateralTrade.Offer`: staying out (`none`) or naming a price (`some p`).
* `BilateralTrade.Offer.allowed`: the offers that a menu allows. Staying out is always allowed.
* `BilateralTrade.BuyerOffer.profit`: the buyer's expected profit, `(v - p) * P(c ≤ p)`.
* `BilateralTrade.BuyerOffer.gains`: the expected gains from trade, `E[(v - c) * 1{c ≤ p}]`.
* `BilateralTrade.BuyerOffer.firstBestGains`: the first-best expected gains, `E[(v - c)⁺]`.
* `BilateralTrade.BuyerOffer.IsBestResponse`: feasibility together with optimality among the
  allowed offers, stated with Mathlib's `IsMaxOn`.

## Integrability

`profit` uses the cost distribution function and is meaningful for every cost law. `gains` and
`firstBestGains` are Bochner integrals, and Lean gives a Bochner integral the value zero when its
integrand is not integrable. Each of the two has its own integrand, and the condition concerns the
lower tail of the cost law only:

* `gains costLaw v (some p)` integrates `v - c` over the costs `c ≤ p`. This integrand is bounded
  above by `v - m` when `m ≤ c`, so it is integrable as soon as costs are bounded below
  (`integrableOn_gains_integrand`).
* `firstBestGains costLaw v` integrates `max (v - c) 0` over all costs. It is integrable under
  the same lower bound (`integrable_firstBestGains_integrand`).

Neither condition restricts the upper tail: a cost law whose mean is infinite because of its upper
tail still gives finite gains. A theorem that interprets these integrals as expected gains should
assume or derive the two integrability statements. A cost law concentrated on finitely many points
satisfies both.

## Implementation notes

`firstBestGains` is the benchmark that the direct mechanisms of the bilateral layer use as well.
[#824](https://github.com/matheconlib/matheconlib/issues/824) proposes one shared definition,
`BilateralTrade.firstBestGains`, with the same integrand, and a lemma
`BilateralTrade.integrable_firstBestGains_integrand` with the statement used here. The two
declarations of those names in this file are to be replaced by the shared ones when they land.

## References

* Saurav Bellam (2026), *Improved Welfare Bounds for Buyer-Offering with a Reserve in Bilateral
  Trade*, Section 2 (the model with a reserve) and Definition 4 in Appendix G (price menus).
  [arXiv:2612.03036](https://arxiv.org/abs/2612.03036). The paper assumes nonnegative costs and
  values, finite means, and nonempty closed menus of nonnegative prices. None of these is part of
  the definitions here.
* Shahar Dobzinski and Ariel Shaulker (2026), *Welfare maximization in bilateral trade: improved
  approximation guarantees beyond the fixed price barrier*, which introduces buyer-offering with a
  reserve. [arXiv:2606.04890](https://arxiv.org/abs/2606.04890).

The definitions restate `Brproofs/Model.lean` from the ancillary files of Bellam (2026), by the
same author, over `ValueDistribution` and a menu in place of a seller with finitely many types and
a reserve.

## Tags

bilateral trade, take-it-or-leave-it offer, reserve price, price menu, gains from trade
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace MathEconLib.BilateralTrade

/-- A take-it-or-leave-it offer: `none` is staying out, `some p` names the price `p`. -/
abbrev Offer := Option ℝ

/-- The offers that a menu of prices allows: staying out, or a price in the menu. -/
def Offer.allowed (menu : Set ℝ) : Set Offer := {o | ∀ p ∈ o, p ∈ menu}

namespace Offer

variable {menu menu' : Set ℝ} {p : ℝ}

/-- Staying out is allowed by every menu, including the empty one. -/
@[simp]
theorem none_mem_allowed (menu : Set ℝ) : (none : Offer) ∈ allowed menu := by
  simp [allowed]

/-- A price is an allowed offer exactly when it is in the menu. -/
@[simp]
theorem some_mem_allowed : (some p : Offer) ∈ allowed menu ↔ p ∈ menu := by
  simp [allowed]

/-- A larger menu allows more offers. -/
theorem allowed_mono (h : menu ⊆ menu') : allowed menu ⊆ allowed menu' :=
  fun _ ho p hp ↦ h (ho p hp)

end Offer

namespace BuyerOffer

variable (costLaw : ValueDistribution)

/-- The buyer's expected profit at value `v`: `(v - p) * P(c ≤ p)` from naming the price `p`, and
`0` from staying out. The seller accepts when his cost equals the price. -/
def profit (v : ℝ) : Offer → ℝ
  | none => 0
  | some p => (v - p) * cdf (costLaw : Measure ℝ) p

/-- The expected gains from trade at value `v`: `E[(v - c) * 1{c ≤ p}]` when the buyer names the
price `p`, and `0` when she stays out.

The Bochner integral takes its default value zero if `c ↦ v - c` is not integrable over the costs
`c ≤ p`. See `integrableOn_gains_integrand`. -/
def gains (v : ℝ) : Offer → ℝ
  | none => 0
  | some p => ∫ c in Iic p, (v - c) ∂(costLaw : Measure ℝ)

/-- The first-best expected gains from trade at value `v`: `E[(v - c)⁺]`.

The Bochner integral takes its default value zero if `c ↦ max (v - c) 0` is not integrable. See
`integrable_firstBestGains_integrand`. -/
def firstBestGains (v : ℝ) : ℝ := ∫ c, max (v - c) 0 ∂(costLaw : Measure ℝ)

/-- `o` is a best response at value `v`: the menu allows it, and no allowed offer is more
profitable. -/
def IsBestResponse (menu : Set ℝ) (v : ℝ) (o : Offer) : Prop :=
  o ∈ Offer.allowed menu ∧ IsMaxOn (profit costLaw v) (Offer.allowed menu) o

variable {costLaw} {menu : Set ℝ} {v p : ℝ} {o : Offer}

@[simp]
theorem profit_none : profit costLaw v none = 0 := rfl

@[simp]
theorem profit_some : profit costLaw v (some p) = (v - p) * cdf (costLaw : Measure ℝ) p := rfl

@[simp]
theorem gains_none : gains costLaw v none = 0 := rfl

@[simp]
theorem gains_some :
    gains costLaw v (some p) = ∫ c in Iic p, (v - c) ∂(costLaw : Measure ℝ) := rfl

/-- A best response is an allowed offer that is at least as profitable as every allowed offer. -/
theorem isBestResponse_iff :
    IsBestResponse costLaw menu v o ↔
      o ∈ Offer.allowed menu ∧
        ∀ o' ∈ Offer.allowed menu, profit costLaw v o' ≤ profit costLaw v o :=
  Iff.rfl

/-- The menu allows a best response. -/
theorem IsBestResponse.mem_allowed (h : IsBestResponse costLaw menu v o) :
    o ∈ Offer.allowed menu :=
  h.1

/-- A best response is at least as profitable as every allowed offer. -/
theorem IsBestResponse.profit_le (h : IsBestResponse costLaw menu v o) {o' : Offer}
    (ho' : o' ∈ Offer.allowed menu) : profit costLaw v o' ≤ profit costLaw v o :=
  h.2 ho'

/-- A best response is at least as profitable as every price in the menu. -/
theorem IsBestResponse.profit_some_le (h : IsBestResponse costLaw menu v o) (hp : p ∈ menu) :
    (v - p) * cdf (costLaw : Measure ℝ) p ≤ profit costLaw v o :=
  h.profit_le (Offer.some_mem_allowed.2 hp)

/-- A best response never makes an expected loss, because staying out is always allowed. -/
theorem IsBestResponse.profit_nonneg (h : IsBestResponse costLaw menu v o) :
    0 ≤ profit costLaw v o :=
  h.profit_le (Offer.none_mem_allowed menu)

/-- Under the empty menu, staying out is the only best response. -/
@[simp]
theorem isBestResponse_empty : IsBestResponse costLaw ∅ v o ↔ o = none := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · cases o with
    | none => rfl
    | some p => exact absurd (Offer.some_mem_allowed.1 h.mem_allowed) (notMem_empty p)
  · rintro rfl
    refine ⟨Offer.none_mem_allowed ∅, fun o' ho' ↦ ?_⟩
    cases o' with
    | none => exact le_rfl
    | some p => exact absurd (Offer.some_mem_allowed.1 ho') (notMem_empty p)

/-! ### Integrability under a lower bound on costs -/

/-- If costs are bounded below, the gains from trading at costs `c ≤ p` are integrable. No
condition on the upper tail of the cost law is needed. -/
theorem integrableOn_gains_integrand {m : ℝ} (hcost : ∀ᵐ c ∂(costLaw : Measure ℝ), m ≤ c)
    (v p : ℝ) : IntegrableOn (fun c ↦ v - c) (Iic p) (costLaw : Measure ℝ) := by
  refine Integrable.mono' (integrable_const (max |v - p| |v - m|))
    (measurable_const.sub measurable_id).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_of_ae hcost, ae_restrict_mem measurableSet_Iic] with c hmc hcp
  rw [Real.norm_eq_abs]
  exact abs_le_max_abs_abs (sub_le_sub_left hcp v) (sub_le_sub_left hmc v)

/-- If costs are bounded below, the first-best gains from trade are integrable. No condition on
the upper tail of the cost law is needed. -/
theorem integrable_firstBestGains_integrand {m : ℝ}
    (hcost : ∀ᵐ c ∂(costLaw : Measure ℝ), m ≤ c) (v : ℝ) :
    Integrable (fun c ↦ max (v - c) 0) (costLaw : Measure ℝ) := by
  refine Integrable.mono' (integrable_const (max (v - m) 0))
    ((measurable_const.sub measurable_id).max measurable_const).aestronglyMeasurable ?_
  filter_upwards [hcost] with c hc
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le_max (sub_le_sub_left hc v) le_rfl

end BuyerOffer

end MathEconLib.BilateralTrade
