/-
Copyright (c) 2026 Bradford Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bradford Cowgill
-/
module

public import MathEconLib.Mechanism.BilateralTrade.OptimalGains
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Gains from a menu containing every possible seller cost

Suppose the cost law is concentrated on a finite set of `k` prices in the buyer's menu.
Every optimal offer achieves at least a `1 / k` share of first-best gains at each buyer value.
For each cost separately, the buyer can offer that price or stay out. Her optimal profit
therefore covers that cost's contribution to the first best. Summing counts her profit `k`
times, and the seller's share of trade surplus is nonnegative.

The menu may contain additional prices. The bound uses the size of the specified set, even if
some of its costs have zero probability. It does not require a buyer distribution.

## References

The price-menu model is from Saurav Bellam (2026), *Improved Welfare Bounds for Buyer-Offering
with a Reserve in Bilateral Trade*, Appendix G, Definition 4.
[arXiv:2612.03036](https://arxiv.org/abs/2612.03036).
This argument bounds gains from trade. Appendix A of the paper bounds welfare.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace MathEconLib.BilateralTrade.BuyerOffer

variable {costLaw : ValueDistribution}

/-- Against a law concentrated on a finite set, the expectation of any real-valued function
is the sum of its values weighted by the atom masses. -/
theorem integral_eq_sum_of_ae_mem_finset (S : Finset ℝ)
    (hs : ∀ᵐ c ∂(costLaw : Measure ℝ), c ∈ S) (g : ℝ → ℝ) :
    ∫ c, g c ∂(costLaw : Measure ℝ) =
      ∑ c ∈ S, (costLaw : Measure ℝ).real {c} * g c := by
  have hr : (costLaw : Measure ℝ).restrict (S : Set ℝ) = (costLaw : Measure ℝ) :=
    Measure.restrict_eq_self_of_ae_mem hs
  simpa only [hr, smul_eq_mul] using
    (setIntegral_finset (μ := (costLaw : Measure ℝ)) (f := g) S
      IntegrableOn.finset)

/-- Every best response to a menu containing a finite set of full cost probability achieves
at least the reciprocal of its cardinality times the first-best gains. -/
theorem firstBestGains_le_card_mul_gains (S : Finset ℝ)
    (hs : ∀ᵐ c ∂(costLaw : Measure ℝ), c ∈ S) {menu : Set ℝ}
    (hm : ∀ c ∈ S, c ∈ menu) {v : ℝ} {o : Offer}
    (h : IsBestResponse costLaw menu v o) :
    firstBestGains costLaw v ≤ (S.card : ℝ) * gains costLaw v o := by
  obtain ⟨m, hmin⟩ := S.finite_toSet.bddBelow
  have hlower : ∀ᵐ c ∂(costLaw : Measure ℝ), m ≤ c :=
    hs.mono fun _ hc ↦ hmin hc
  have hpg := profit_le_gains hlower v o
  rw [firstBestGains, integral_eq_sum_of_ae_mem_finset S hs]
  calc
    _ ≤ ∑ _c ∈ S, gains costLaw v o := by
      refine Finset.sum_le_sum fun c hc ↦ ?_
      have hF : (costLaw : Measure ℝ).real {c} ≤ cdf (costLaw : Measure ℝ) c := by
        rw [cdf_eq_real]
        exact measureReal_mono (singleton_subset_iff.2 self_mem_Iic)
      refine (mul_le_mul_of_nonneg_right hF (le_max_right (v - c) 0)).trans ?_
      rw [mul_comm, max_mul_of_nonneg _ _ (cdf_nonneg _ _), zero_mul]
      exact max_le ((h.profit_some_le (hm c hc)).trans hpg) (h.profit_nonneg.trans hpg)
    _ = _ := by simp [nsmul_eq_mul]

end MathEconLib.BilateralTrade.BuyerOffer
