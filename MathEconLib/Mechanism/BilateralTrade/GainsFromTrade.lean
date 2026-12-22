/-
Copyright (c) 2026 Daniel Lyng, Arthur Freitas Ramos, Bradford Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Lyng, Arthur Freitas Ramos, Bradford Cowgill
-/
module

public import MathEconLib.ValueDistribution.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Integral.Prod

/-!
# First-best gains from bilateral trade

For a buyer with value `v`, efficient trade creates `max (v - c) 0` at seller cost `c`.
This benchmark applies to one unit or to a fixed package sold as a whole. At equality,
both trade and no trade give zero gains. An almost-sure lower bound on costs suffices
to integrate these gains against any cost law, including a law with atoms.

## References

* Roger B. Myerson and Mark A. Satterthwaite (1983), *Efficient mechanisms for bilateral
  trading*, §3. [DOI](https://doi.org/10.1016/0022-0531(83)90048-0).
* Saurav Bellam (2026), *Improved Welfare Bounds for Buyer-Offering with a Reserve in
  Bilateral Trade*, §3.1. [Preprint](https://arxiv.org/abs/2612.03036).

The CDF argument adapts Daniel Lyng and Arthur Freitas Ramos's
[`integral_posPart_sub`](https://github.com/matheconlib/matheconlib/blob/64f69a9293896744a735771aa63219bf66f3a06a/MathEconLib/Mechanism/BilateralTrade/MyersonSatterthwaite.lean#L129)
to costs bounded only from below.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace MathEconLib.BilateralTrade

/-- Expected efficient gains at value `v` under the seller's cost law `D`. The Bochner
integral takes its default value zero if the positive part is nonintegrable. -/
def firstBestGains (D : ValueDistribution) (v : ℝ) : ℝ :=
  ∫ c, max (v - c) 0 ∂(D : Measure ℝ)

/-- An almost-sure lower bound on costs makes the efficient gains integrable at every value. -/
theorem integrable_firstBestGains_integrand {D : ValueDistribution} {m : ℝ}
    (hD : ∀ᵐ c ∂(D : Measure ℝ), m ≤ c) (v : ℝ) :
    Integrable (fun c ↦ max (v - c) 0) (D : Measure ℝ) := by
  refine Integrable.mono' (integrable_const (max (v - m) 0))
    ((measurable_const.sub measurable_id).max measurable_const).aestronglyMeasurable ?_
  filter_upwards [hD] with c hc
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le_max (sub_le_sub_left hc v) le_rfl

/-- At a fixed cost, the efficient gains are the length of the interval of cutoffs
between the cost and the buyer's value. -/
private lemma integral_cost_step {m c v : ℝ} (hc : m ≤ c) :
    (∫ t in Ioc m v, if c ≤ t then (1 : ℝ) else 0) = max (v - c) 0 := by
  have hset : Ioc m v ∩ Ici c =ᵐ[volume] Ioc c v := by
    have h : Ioc m v ∩ Ici c =ᵐ[volume] Ioc m v ∩ Ioi c :=
      Filter.EventuallyEqSet.inter .rfl Ioi_ae_eq_Ici.symm
    rwa [Ioc_inter_Ioi, sup_eq_right.mpr hc] at h
  change (∫ t in Ioc m v, (Ici c).indicator (fun _ ↦ (1 : ℝ)) t) = _
  rw [setIntegral_indicator measurableSet_Ici, setIntegral_congr_set hset,
    setIntegral_const, Real.volume_real_Ioc, smul_eq_mul, mul_one]

/-- For a cost law supported above `m` and a buyer value `v ≥ m`, the first-best gains are
the integral of the cost CDF from `m` to `v`. -/
theorem firstBestGains_eq_integral_cdf {D : ValueDistribution} {m v : ℝ}
    (hD : ∀ᵐ c ∂(D : Measure ℝ), m ≤ c) (hmv : m ≤ v) :
    firstBestGains D v = ∫ t in m..v, cdf (D : Measure ℝ) t := by
  have hcdf : ∀ t, cdf (D : Measure ℝ) t =
      ∫ c, (if c ≤ t then (1 : ℝ) else 0) ∂(D : Measure ℝ) := by
    intro t
    rw [cdf_eq_real, ← integral_indicator_one measurableSet_Iic]
    rfl
  have hint : Integrable (Function.uncurry fun (t c : ℝ) ↦ if c ≤ t then (1 : ℝ) else 0)
      ((volume.restrict (Ioc m v)).prod (D : Measure ℝ)) := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ (Filter.Eventually.of_forall fun p ↦ ?_)
    · exact (Measurable.ite (measurableSet_le measurable_snd measurable_fst) measurable_const
        measurable_const).aestronglyMeasurable
    · simp only [Function.uncurry]
      split_ifs <;> simp
  simp_rw [hcdf]
  rw [intervalIntegral.integral_of_le hmv, integral_integral_swap hint]
  apply integral_congr_ae
  filter_upwards [hD] with c hc using (integral_cost_step hc).symm

end MathEconLib.BilateralTrade
