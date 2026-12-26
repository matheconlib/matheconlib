/-
Copyright (c) 2026 Saurav Bellam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Saurav Bellam
-/
module

public import MathEconLib.Mechanism.BilateralTrade.BuyerOffer
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Existence of a best response to a closed price menu

In buyer-offering from a price menu, the buyer with value `v` stays out or names a price `p` from
the menu, and earns `(v - p) * P(c ≤ p)`. The results on `BuyerOffer.IsBestResponse` take a best
response as given. This file shows that one exists when the menu is closed and its low prices are
harmless.

The argument is the one in Section 2 of Bellam (2026). A price above `v` never earns a positive
profit, so staying out is at least as good. On the prices up to `v`, the factor `v - p` is
nonnegative and continuous, and the acceptance probability is nondecreasing and right-continuous,
so the profit is upper semicontinuous (`upperSemicontinuousOn_profit_some`). If the menu is closed
and the prices that matter are bounded below by some `b`, they form the compact set
`menu ∩ Set.Icc b v`, on which the profit attains its maximum. The maximizer is a best response.
If that set is empty, staying out is one.

## Main statements

* `BuyerOffer.upperSemicontinuousOn_profit_some`: at prices up to the buyer's value, her profit is
  upper semicontinuous in the price.
* `BuyerOffer.exists_isBestResponse_of_isClosed`: a best response exists at every value if the
  menu is closed and every menu price below some `b` is accepted with probability zero.
* `BuyerOffer.exists_isBestResponse_of_isClosed_of_bddBelow`: the case of a closed menu that is
  bounded below. This covers a reserve `Set.Ici r`, a fixed price `{p}`, every finite menu, and
  the empty menu.
* `BuyerOffer.exists_isBestResponse_of_isClosed_of_ae_le`: the case of a closed menu and costs
  bounded below almost surely. This covers the plain buyer's offer `Set.univ`.
* `BuyerOffer.exists_forall_isBestResponse_of_isClosed`: under the general condition, an offer
  rule that selects a best response at every value.

## Assumptions

Closedness cannot be dropped. Against a seller whose cost is certainly `0`, a buyer with value `1`
who may name any price in `Set.Ioi 0` earns `1 - p`, and no price attains the supremum `1`
(checked in `MathEconLibTest/Mechanism/BestResponseExistencePublicImport.lean`).

Some condition on low prices is needed, and the one used here is sufficient but not necessary.
If the cost is `-4 ^ k` with probability `2 ^ (-k)` for `k = 1, 2, …`, the price `-4 ^ k` is
accepted with probability `2 ^ (1 - k)` and earns `(v + 4 ^ k) * 2 ^ (1 - k)`, which is unbounded
in `k` at every value `v`. So no offer from the closed menu `Set.univ` is a best response. This
example is not formalized.

Nothing is assumed about the sign of costs, prices or the value, and the cost law is arbitrary in
the first two existence statements.

## Scope

The offer rule in `exists_forall_isBestResponse_of_isClosed` is obtained by choice. It is not
claimed to be measurable, and nothing here selects among several best responses.

## References

Saurav Bellam (2026), *Improved Welfare Bounds for Buyer-Offering with a Reserve in Bilateral
Trade*, Section 2. [arXiv:2612.03036](https://arxiv.org/abs/2612.03036). The paper states
existence for a reserve and nonnegative costs and values, and for closed menus of nonnegative
prices in Appendix G. Its ancillary Lean files do not formalize existence.

## Tags

bilateral trade, take-it-or-leave-it offer, price menu, best response, existence
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace MathEconLib.BilateralTrade.BuyerOffer

variable {costLaw : ValueDistribution} {menu : Set ℝ} {b m : ℝ}

/-- At prices up to the buyer's value, her profit is upper semicontinuous in the price: the
acceptance probability is nondecreasing and right-continuous, and the margin `v - p` is
nonnegative there. -/
theorem upperSemicontinuousOn_profit_some (costLaw : ValueDistribution) (v : ℝ) :
    UpperSemicontinuousOn (fun p ↦ profit costLaw v (some p)) (Iic v) := by
  intro p₀ _ y hy
  simp only [profit_some] at hy ⊢
  -- By right-continuity, the profit at `p₀` stays below `y` with the acceptance probability of a
  -- slightly higher price `q`.
  obtain ⟨q, hq, hqy⟩ : ∃ q, p₀ < q ∧ (v - p₀) * cdf (costLaw : Measure ℝ) q < y := by
    have hright : ∀ᶠ q in 𝓝[>] p₀, (v - p₀) * cdf (costLaw : Measure ℝ) q < y :=
      ((((cdf (costLaw : Measure ℝ)).right_continuous p₀).tendsto.const_mul (v - p₀)).mono_left
        (nhdsWithin_mono p₀ Ioi_subset_Ici_self)).eventually_lt_const hy
    obtain ⟨q, hqy, hq⟩ := (hright.and self_mem_nhdsWithin).exists
    exact ⟨q, hq, hqy⟩
  -- Near `p₀`, prices are below `q`, and the margin is close to `v - p₀`.
  have hcont : ∀ᶠ p in 𝓝 p₀, (v - p) * cdf (costLaw : Measure ℝ) q < y :=
    (((continuous_const.sub continuous_id).mul continuous_const).tendsto p₀).eventually_lt_const
      hqy
  filter_upwards [nhdsWithin_le_nhds hcont, nhdsWithin_le_nhds (eventually_lt_nhds hq),
    self_mem_nhdsWithin] with p hp hpq hpv
  exact (mul_le_mul_of_nonneg_left (monotone_cdf _ hpq.le) (sub_nonneg.2 hpv)).trans_lt hp

/-- **Existence of a best response.** If the menu is closed, and every menu price below some `b`
is accepted with probability zero, the buyer has a best response at every value. -/
theorem exists_isBestResponse_of_isClosed (hmenu : IsClosed menu)
    (hb : ∀ p ∈ menu, p < b → cdf (costLaw : Measure ℝ) p = 0) (v : ℝ) :
    ∃ o, IsBestResponse costLaw menu v o := by
  -- A menu price outside `[b, v]` earns no positive profit.
  have hout : ∀ p ∈ menu, p ∉ Icc b v → profit costLaw v (some p) ≤ 0 := by
    intro p hp hpK
    rw [profit_some]
    by_cases hpb : p < b
    · rw [hb p hp hpb, mul_zero]
    · have hvp : v < p := by
        by_contra h
        exact hpK ⟨not_lt.1 hpb, not_lt.1 h⟩
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hvp.le) (cdf_nonneg _ _)
  rcases (menu ∩ Icc b v).eq_empty_or_nonempty with hK | hK
  · -- No menu price lies in `[b, v]`, so staying out is a best response.
    refine ⟨none, isBestResponse_iff.2 ⟨Offer.none_mem_allowed menu, fun o ho ↦ ?_⟩⟩
    cases o with
    | none => exact le_rfl
    | some p =>
      have hp := Offer.some_mem_allowed.1 ho
      exact hout p hp fun hpK ↦ eq_empty_iff_forall_notMem.1 hK p ⟨hp, hpK⟩
  · -- The profit attains its maximum over the menu prices in `[b, v]`.
    obtain ⟨p, hpK, hmax⟩ := UpperSemicontinuousOn.exists_isMaxOn hK
      (isCompact_Icc.inter_left hmenu)
      ((upperSemicontinuousOn_profit_some costLaw v).mono fun q hq ↦ hq.2.2)
    have hp0 : 0 ≤ profit costLaw v (some p) :=
      mul_nonneg (sub_nonneg.2 hpK.2.2) (cdf_nonneg _ _)
    refine ⟨some p, isBestResponse_iff.2 ⟨Offer.some_mem_allowed.2 hpK.1, fun o ho ↦ ?_⟩⟩
    cases o with
    | none => exact hp0
    | some q =>
      have hq := Offer.some_mem_allowed.1 ho
      by_cases hqK : q ∈ Icc b v
      · exact hmax ⟨hq, hqK⟩
      · exact (hout q hq hqK).trans hp0

/-- A best response exists at every value if the menu is closed and bounded below. A reserve, a
fixed price, a finite menu and the empty menu are such menus. The cost law is arbitrary. -/
theorem exists_isBestResponse_of_isClosed_of_bddBelow (costLaw : ValueDistribution)
    (hmenu : IsClosed menu) (hbdd : BddBelow menu) (v : ℝ) :
    ∃ o, IsBestResponse costLaw menu v o := by
  obtain ⟨b, hb⟩ := hbdd
  exact exists_isBestResponse_of_isClosed hmenu
    (fun p hp hpb ↦ absurd (hb hp) (not_le.2 hpb)) v

/-- A best response exists at every value if the menu is closed and costs are bounded below almost
surely. The menu may be unbounded below, as for the plain buyer's offer `Set.univ`. -/
theorem exists_isBestResponse_of_isClosed_of_ae_le (hmenu : IsClosed menu)
    (hlower : ∀ᵐ c ∂(costLaw : Measure ℝ), m ≤ c) (v : ℝ) :
    ∃ o, IsBestResponse costLaw menu v o := by
  refine exists_isBestResponse_of_isClosed hmenu (b := m) (fun p _ hpm ↦ ?_) v
  have hnull : (costLaw : Measure ℝ) (Iic p) = 0 :=
    measure_mono_null (fun c hc ↦ not_le.2 (lt_of_le_of_lt hc hpm)) (ae_iff.1 hlower)
  rw [cdf_eq_real, measureReal_def, hnull, ENNReal.toReal_zero]

/-- Under the hypotheses of `exists_isBestResponse_of_isClosed`, some offer rule selects a best
response at every value. The rule is obtained by choice and is not claimed to be measurable. -/
theorem exists_forall_isBestResponse_of_isClosed (hmenu : IsClosed menu)
    (hb : ∀ p ∈ menu, p < b → cdf (costLaw : Measure ℝ) p = 0) :
    ∃ σ : ℝ → Offer, ∀ v, IsBestResponse costLaw menu v (σ v) :=
  ⟨fun v ↦ (exists_isBestResponse_of_isClosed hmenu hb v).choose,
    fun v ↦ (exists_isBestResponse_of_isClosed hmenu hb v).choose_spec⟩

end MathEconLib.BilateralTrade.BuyerOffer
