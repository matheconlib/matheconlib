/-
Copyright (c) 2026 Bradford Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bradford Cowgill
-/
module

public import MathEconLib.Mechanism.BilateralTrade.BuyerOffer
import Mathlib.Tactic.Linarith

/-!
# Expected gains under optimal buyer offers

Fix one price menu for all buyer values and a seller cost law bounded below almost surely.
Wherever the selected offers are best responses, gains are nonnegative and monotone in the
buyer's value. All offers with zero acceptance give zero gains. When such offers are optimal,
ties among them can be broken arbitrarily. An optimal price with positive acceptance forces
a higher-value buyer to trade with at least the same probability.

Thus almost-sure optimality makes the resulting gains measurable up to a null set. Since
first-best gains dominate them, integrability of the benchmark suffices for integrability of
realized gains. The offer selection itself can be arbitrary on ties.

## References

Saurav Bellam (2026), *Improved Welfare Bounds for Buyer-Offering with a Reserve in Bilateral
Trade*, §2 and Theorem 1. [arXiv:2612.03036](https://arxiv.org/abs/2612.03036).
The integrability argument here applies to general price menus.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace MathEconLib.BilateralTrade.BuyerOffer

variable {costLaw valueLaw : ValueDistribution} {m : ℝ} {menu : Set ℝ} {σ : ℝ → Offer}

/-- The seller's share of trade surplus is nonnegative on accepted offers. -/
theorem profit_le_gains (hlower : ∀ᵐ c ∂(costLaw : Measure ℝ), m ≤ c) (v : ℝ) (o : Offer) :
    profit costLaw v o ≤ gains costLaw v o := by
  cases o with
  | none => exact le_rfl
  | some p =>
    rw [profit_some, cdf_eq_real, gains_some, mul_comm, ← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_const) (integrableOn_gains_integrand hlower v p)
      measurableSet_Iic fun c hc ↦ sub_le_sub_left hc v

/-- Gains are bounded by the efficient benchmark for every offer. -/
theorem gains_le_firstBestGains (hlower : ∀ᵐ c ∂(costLaw : Measure ℝ), m ≤ c) (v : ℝ) (o : Offer) :
    gains costLaw v o ≤ firstBestGains costLaw v := by
  cases o with
  | none => exact integral_nonneg fun c ↦ le_max_right (v - c) 0
  | some p =>
    rw [gains_some, firstBestGains, ← integral_indicator measurableSet_Iic]
    refine integral_mono ((integrableOn_gains_integrand hlower v p).integrable_indicator
      measurableSet_Iic) (integrable_firstBestGains_integrand hlower v) ?_
    intro c
    rw [indicator_apply]
    split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _

/-- If the lower-value buyer's optimal offer trades with positive probability, the higher-value
buyer's optimal price is at least as high. -/
theorem price_le_of_isBestResponse {x y p q : ℝ} (hxy : x < y)
    (hx : IsBestResponse costLaw menu x (some p)) (hy : IsBestResponse costLaw menu y (some q))
    (hp : 0 < cdf (costLaw : Measure ℝ) p) : p ≤ q := by
  have h₁ := hx.profit_le hy.mem_allowed
  have h₂ := hy.profit_le hx.mem_allowed
  simp only [profit_some] at h₁ h₂
  have hF : cdf (costLaw : Measure ℝ) p ≤ cdf (costLaw : Measure ℝ) q := by
    by_contra! h
    linarith [mul_pos (sub_pos.2 hxy) (sub_pos.2 h)]
  by_contra! h
  rw [← le_antisymm hF (monotone_cdf _ h.le)] at h₁
  exact (not_le_of_gt (mul_lt_mul_of_pos_right (sub_lt_sub_left h x) hp)) h₁

/-- Monotonicity holds on any set of values where the selection is optimal. -/
theorem monotoneOn_gains_of_isBestResponse {s : Set ℝ}
    (hlower : ∀ᵐ c ∂(costLaw : Measure ℝ), m ≤ c)
    (h : ∀ v ∈ s, IsBestResponse costLaw menu v (σ v)) :
    MonotoneOn (fun v ↦ gains costLaw v (σ v)) s := by
  intro x hx y hy hxy
  change gains costLaw x (σ x) ≤ gains costLaw y (σ y)
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hxopt := h x hx
  have hyopt := h y hy
  have hb := hyopt.profit_nonneg.trans (profit_le_gains hlower y (σ y))
  cases he : σ x with
  | none => exact hb
  | some p =>
    rw [he] at hxopt
    rcases (cdf_nonneg (costLaw : Measure ℝ) p).eq_or_lt with hp | hp
    · have hz : (costLaw : Measure ℝ) (Iic p) = 0 := by
        rw [← ofReal_cdf, ← hp, ENNReal.ofReal_zero]
      rw [gains_some, Measure.restrict_eq_zero.mpr hz, integral_zero_measure]
      exact hb
    have hπ := hyopt.profit_le hxopt.mem_allowed
    have hπ' : 0 < profit costLaw y (σ y) := by
      refine lt_of_lt_of_le ?_ hπ
      exact lt_of_le_of_lt hxopt.profit_nonneg
        (mul_lt_mul_of_pos_right (sub_lt_sub_right hlt p) hp)
    cases he' : σ y with
    | none =>
      rw [he', profit_none] at hπ'
      exact (lt_irrefl _ hπ').elim
    | some q =>
      rw [he'] at hyopt hπ'
      have hpq := price_le_of_isBestResponse hlt hxopt hyopt hp
      have hqy : q ≤ y := by
        by_contra! hyq
        exact (not_le_of_gt hπ')
          (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hyq.le) (cdf_nonneg _ _))
      rw [gains_some, gains_some]
      refine (setIntegral_mono_on (integrableOn_gains_integrand hlower x p)
        (integrableOn_gains_integrand hlower y p) measurableSet_Iic
        (fun c _ ↦ sub_le_sub hxy (le_refl c))).trans ?_
      refine setIntegral_mono_set (integrableOn_gains_integrand hlower y q) ?_
        (Filter.Eventually.of_forall fun _ hc ↦ (Iic_subset_Iic.mpr hpq) hc)
      filter_upwards [ae_restrict_mem measurableSet_Iic] with c hc
      exact sub_nonneg.2 ((mem_Iic.1 hc).trans hqy)

/-- For a common menu, no measurability assumption on the offer selector is needed. -/
theorem integrable_gains_of_isBestResponse
    (hlower : ∀ᵐ c ∂(costLaw : Measure ℝ), m ≤ c)
    (h : ∀ᵐ v ∂(valueLaw : Measure ℝ), IsBestResponse costLaw menu v (σ v))
    (hi : Integrable (firstBestGains costLaw) (valueLaw : Measure ℝ)) :
    Integrable (fun v ↦ gains costLaw v (σ v)) (valueLaw : Measure ℝ) := by
  obtain ⟨s, hsub, hs, hzero⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have hs' : ∀ᵐ v ∂(valueLaw : Measure ℝ), v ∈ sᶜ := compl_mem_ae_iff.2 hzero
  have hgood : ∀ v ∈ sᶜ, IsBestResponse costLaw menu v (σ v) :=
    fun v hv ↦ Classical.byContradiction fun hbad ↦ hv (hsub hbad)
  have hm := aemeasurable_restrict_of_monotoneOn (μ := (valueLaw : Measure ℝ)) hs.compl
    (monotoneOn_gains_of_isBestResponse hlower hgood)
  rw [Measure.restrict_eq_self_of_ae_mem hs'] at hm
  refine hi.mono' hm.aestronglyMeasurable ?_
  filter_upwards [h] with v hv
  rw [Real.norm_eq_abs, abs_of_nonneg (hv.profit_nonneg.trans (profit_le_gains hlower v _))]
  exact gains_le_firstBestGains hlower v _

end MathEconLib.BilateralTrade.BuyerOffer
