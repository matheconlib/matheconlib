/-
Copyright (c) 2026 Daniel Lyng, Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Lyng, Arthur Freitas Ramos
-/
module

public import MathEconLib.Mechanism.BilateralTrade.Basic
public import MathEconLib.ValueDistribution.ExpectedPayment

/-!
# The Myerson–Satterthwaite theorem

No bilateral-trade mechanism is Bayesian incentive compatible, interim individually rational, ex
post efficient and ex-ante budget balanced when the interiors of the declared value interval
`[vₗ, vₕ]` and cost interval `[cₗ, cₕ]` intersect and the lower seller endpoint `cₗ` and the upper
buyer endpoint `vₕ` are tight: `P(c ≤ t) > 0` for every `t > cₗ` and `P(v ≥ t) > 0` for every
`t < vₕ` (Myerson and Satterthwaite 1983, §3, Corollary 1).

Efficiency here trades at ties (`c ≤ v`). The paper leaves ties open. With atomless laws a tie has
probability zero at every fixed report, so this choice leaves every interim comparison unchanged.

The proof goes through an exact budget identity. Write `Fₛ` for the CDF of the seller's cost and
`Pᵦ(t) = P(v ≥ t)` for the buyer's closed upper tail. Under incentive compatibility and efficiency,
the difference of expected interim transfers, the buyer's expected payment minus the seller's
expected receipt, equals

`-(∫ t in max vₗ cₗ..min vₕ cₕ, Fₛ t * Pᵦ t) - U_b(vₗ) - U_s(cₕ)`,

where the integral is an oriented interval integral, and `U_b(vₗ)` and `U_s(cₕ)` are the interim
utilities of the lowest buyer value and the highest seller cost. Both rents are nonnegative under
individual rationality, and the integral is positive when the interiors intersect and the
endpoints `cₗ` and `vₕ` are tight, so the mechanism runs a deficit.

The identity needs no density and no atomlessness. Efficiency makes the buyer's interim trade
probability `Fₛ` and the seller's `Pᵦ`, and the density-free expected-payment identity
`ValueDistribution.expectedPayment_eq_integral_value_mul_q_sub_integral_tail` applies to the
buyer's problem and to the seller's reflected problem. The expected gains from trade are
`∫ Fₛ * Pᵦ` over the joint type span (`integral_mul_cdf_sub_integral_mul_probAtLeast`), and the two
rent integrals overlap on `[max vₗ cₗ, min vₕ cₕ]`.

## Main statements

* `integral_mul_cdf_sub_integral_mul_probAtLeast`: Expected gains from efficient trade.
* `BilateralMechanism.budgetSurplus_eq`: The budget identity.
* `BilateralMechanism.myerson_satterthwaite`: The impossibility theorem.

## Implementation notes

Incentive compatibility and individual rationality are required at every type in the declared
intervals, as in `SingleParameterProblem`. For discrete laws this is stronger than requiring them
on the support only, and with support-only incentive constraints efficient, budget-balanced
mechanisms can exist for discrete laws.

## References

Roger B. Myerson and Mark A. Satterthwaite (1983), *Efficient mechanisms for bilateral trading*,
Journal of Economic Theory **29**(2), 265–281.
[DOI](https://doi.org/10.1016/0022-0531(83)90048-0).

The proof architecture (payment identities for both traders, a gains-from-trade identity, and the
collapse of the rent integrals onto the overlap) follows Daniel Lyng's Econlib,
`MechanismDesign/Transfers/Bilateral/MyersonSatterthwaite.lean` at commit
[`d7bd947`](https://github.com/danlyng/Econlib/tree/d7bd9477476cade1c6695c8891746048ceddc52f),
Apache 2.0. That version assumes continuous positive densities; this one does not.

## Tags

bilateral trade, myerson-satterthwaite, budget balance, impossibility
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace MathEconLib.BilateralTrade

/-! ## Distribution lemmas -/

/-- A law supported on a larger interval. -/
lemma isSupportedOnInterval_mono {D : ValueDistribution} {a b a' b' : ℝ}
    (h : D.IsSupportedOnInterval a b) (ha : a' ≤ a) (hb : b ≤ b') :
    D.IsSupportedOnInterval a' b' := by
  filter_upwards [h] with x hx
  exact ⟨ha.trans hx.1, hx.2.trans hb⟩

/-- A law with bounded support has an integrable identity. -/
lemma integrable_id_of_isSupportedOnInterval {D : ValueDistribution} {a b : ℝ}
    (h : D.IsSupportedOnInterval a b) : Integrable (fun x : ℝ ↦ x) (D : Measure ℝ) := by
  refine Integrable.mono' (integrable_const (max |a| |b|))
    measurable_id.aestronglyMeasurable ?_
  filter_upwards [h] with x hx
  rw [Real.norm_eq_abs]
  exact abs_le_max_abs_abs hx.1 hx.2

/-- The interval integral of the step at `c`, from below `c`. -/
private lemma intervalIntegral_step {m c v : ℝ} (hmc : m ≤ c) (hmv : m ≤ v) :
    ∫ t in m..v, (if c ≤ t then (1 : ℝ) else 0) = if c ≤ v then v - c else 0 := by
  have hmono : Monotone fun t : ℝ ↦ if c ≤ t then (1 : ℝ) else 0 := by
    intro a b hab
    by_cases ha : c ≤ a
    · simp [ha, ha.trans hab]
    · by_cases hb : c ≤ b <;> simp [ha, hb]
  by_cases hcv : c ≤ v
  · rw [ite_eq_left hcv, ← intervalIntegral.integral_add_adjacent_intervals
      (hmono.intervalIntegrable (a := m) (b := c)) (hmono.intervalIntegrable (a := c) (b := v))]
    have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ c := by
      rw [ae_iff]
      simp [measure_singleton]
    have h₁ : ∫ t in m..c, (if c ≤ t then (1 : ℝ) else 0) = 0 := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : ℝ)) ?_,
        intervalIntegral.integral_zero]
      filter_upwards [hne] with t ht htm
      rw [uIoc_of_le hmc] at htm
      simp [not_le.mpr (lt_of_le_of_ne htm.2 ht)]
    have h₂ : ∫ t in c..v, (if c ≤ t then (1 : ℝ) else 0) = v - c := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ)) ?_]
      · simp
      intro t ht
      rw [uIcc_of_le hcv] at ht
      simp [ht.1]
    rw [h₁, h₂, zero_add]
  · rw [ite_eq_right hcv, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) ?_,
      intervalIntegral.integral_zero]
    intro t ht
    rw [uIcc_of_le hmv] at ht
    simp [not_le.mpr (lt_of_le_of_lt ht.2 (not_le.mp hcv))]

/-- **Expected surplus over a random cost.** For a cost law supported above `m`, the expected
surplus `E[(v - c)⁺]` of a value `v ≥ m` is the integral of the cost CDF from `m` to `v`. -/
private lemma integral_posPart_sub {D : ValueDistribution} {m M : ℝ}
    (hD : D.IsSupportedOnInterval m M) {v : ℝ} (hmv : m ≤ v) :
    ∫ c, (if c ≤ v then v - c else 0) ∂(D : Measure ℝ) =
      ∫ t in m..v, cdf (D : Measure ℝ) t := by
  have hcdf : ∀ t, cdf (D : Measure ℝ) t =
      ∫ c, (if c ≤ t then (1 : ℝ) else 0) ∂(D : Measure ℝ) := by
    intro t
    rw [cdf_eq_real, ← integral_indicator_one measurableSet_Iic]
    rfl
  simp_rw [hcdf]
  have hint : Integrable (Function.uncurry fun (t c : ℝ) ↦ if c ≤ t then (1 : ℝ) else 0)
      ((volume.restrict (Ioc m v)).prod (D : Measure ℝ)) := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ (Filter.Eventually.of_forall fun p ↦ ?_)
    · exact (Measurable.ite (measurableSet_le measurable_snd measurable_fst) measurable_const
        measurable_const).aestronglyMeasurable
    · simp only [Function.uncurry]
      split_ifs <;> simp
  rw [intervalIntegral.integral_of_le hmv, integral_integral_swap hint]
  refine integral_congr_ae ?_
  filter_upwards [hD] with c hc
  rw [← intervalIntegral.integral_of_le hmv, intervalIntegral_step hc.1 hmv]

/-- **Expected gains from efficient trade.** For independent value and cost laws supported on
`[m, M]`, the expected value of trade minus its expected cost, both taken on the event that the
cost does not exceed the value, is the integral of the cost CDF times the value's closed upper
tail over `[m, M]`. -/
theorem integral_mul_cdf_sub_integral_mul_probAtLeast {Db Ds : ValueDistribution} {m M : ℝ}
    (hb : Db.IsSupportedOnInterval m M) (hs : Ds.IsSupportedOnInterval m M) :
    (∫ v, v * cdf (Ds : Measure ℝ) v ∂(Db : Measure ℝ)) -
        ∫ c, c * Db.probAtLeast c ∂(Ds : Measure ℝ) =
      ∫ t in m..M, cdf (Ds : Measure ℝ) t * Db.probAtLeast t := by
  set F : ℝ → ℝ → ℝ := fun v c ↦ if c ≤ v then c else 0 with hF
  have hFint : Integrable (Function.uncurry F) ((Db : Measure ℝ).prod (Ds : Measure ℝ)) := by
    refine Integrable.mono' (((integrable_id_of_isSupportedOnInterval hs).abs).comp_snd
      (Db : Measure ℝ)) ?_ (Filter.Eventually.of_forall fun p ↦ ?_)
    · exact (Measurable.ite (measurableSet_le measurable_snd measurable_fst) measurable_snd
        measurable_const).aestronglyMeasurable
    · simp only [Function.uncurry, hF]
      split_ifs <;> simp
  -- The cross term, integrated in either order.
  have hcross : ∫ v, (∫ c, F v c ∂(Ds : Measure ℝ)) ∂(Db : Measure ℝ) =
      ∫ c, c * Db.probAtLeast c ∂(Ds : Measure ℝ) := by
    rw [integral_integral_swap hFint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun c ↦ ?_)
    have : (fun v ↦ F v c) = (Ici c).indicator fun _ ↦ c := by
      funext v
      by_cases hcv : c ≤ v <;> simp [hF, hcv]
    simp only [this, integral_indicator_const _ measurableSet_Ici, smul_eq_mul,
      ValueDistribution.probAtLeast, ProbabilityMeasure.measureReal_eq_coe_coeFn]
    ring
  -- Pointwise, `v * F_s(v) - E[c; c ≤ v]` is the integrated cost CDF.
  have hpoint : ∀ᵐ v ∂(Db : Measure ℝ),
      v * cdf (Ds : Measure ℝ) v - ∫ c, F v c ∂(Ds : Measure ℝ) =
        ∫ t in m..v, cdf (Ds : Measure ℝ) t := by
    filter_upwards [hb] with v hv
    rw [← integral_posPart_sub hs hv.1]
    have hval : v * cdf (Ds : Measure ℝ) v =
        ∫ c, (if c ≤ v then v else 0) ∂(Ds : Measure ℝ) := by
      have : (fun c : ℝ ↦ if c ≤ v then v else 0) = (Iic v).indicator fun _ ↦ v := by
        funext c
        by_cases hcv : c ≤ v <;> simp [hcv]
      rw [this, integral_indicator_const _ measurableSet_Iic, smul_eq_mul, cdf_eq_real, mul_comm]
    have hint₁ : Integrable (fun c : ℝ ↦ if c ≤ v then v else 0) (Ds : Measure ℝ) := by
      refine Integrable.mono' (integrable_const |v|) ?_ (Filter.Eventually.of_forall fun c ↦ ?_)
      · exact (Measurable.ite measurableSet_Iic measurable_const
          measurable_const).aestronglyMeasurable
      · split_ifs <;> simp
    have hint₂ : Integrable (fun c ↦ F v c) (Ds : Measure ℝ) := by
      refine Integrable.mono' (integrable_id_of_isSupportedOnInterval hs).abs ?_
        (Filter.Eventually.of_forall fun c ↦ ?_)
      · exact (Measurable.ite measurableSet_Iic measurable_id
          measurable_const).aestronglyMeasurable
      · simp only [hF]
        split_ifs <;> simp
    rw [hval, ← integral_sub hint₁ hint₂]
    refine integral_congr_ae (Filter.Eventually.of_forall fun c ↦ ?_)
    simp only [hF]
    split_ifs <;> ring
  have hvalint : Integrable (fun v ↦ v * cdf (Ds : Measure ℝ) v) (Db : Measure ℝ) := by
    refine Integrable.mono' (integrable_id_of_isSupportedOnInterval hb).abs
      (measurable_id.mul (cdf (Ds : Measure ℝ)).mono.measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg v)
      ((abs_of_nonneg (cdf_nonneg _ v)).symm ▸ cdf_le_one _ v)
  have hgint : Integrable (fun v ↦ ∫ c, F v c ∂(Ds : Measure ℝ)) (Db : Measure ℝ) :=
    hFint.integral_prod_left
  rw [← hcross, ← integral_sub hvalint hgint, integral_congr_ae hpoint]
  exact ValueDistribution.integral_intervalIntegral_eq_integral_mul_probAtLeast Db
    (BilateralTrade.le_of_isSupportedOnInterval hb) hb (cdf (Ds : Measure ℝ)).mono.measurable
    (cdf (Ds : Measure ℝ)).mono.intervalIntegrable fun t _ ↦ cdf_nonneg _ t

/-- Interval integrals over two intervals add up to the integrals over their hull and their
overlap. -/
private lemma intervalIntegral_add_eq_hull_add_overlap {f : ℝ → ℝ}
    (hf : ∀ a b, IntervalIntegrable f volume a b) (a b c d : ℝ) :
    (∫ t in a..b, f t) + ∫ t in c..d, f t =
      (∫ t in min a c..max b d, f t) + ∫ t in max a c..min b d, f t := by
  have key : ∀ x y, ∫ t in x..y, f t = (∫ t in (0 : ℝ)..y, f t) - ∫ t in (0 : ℝ)..x, f t := by
    intro x y
    rw [eq_sub_iff_add_eq', intervalIntegral.integral_add_adjacent_intervals (hf 0 x) (hf x y)]
  rw [key a b, key c d, key (min a c), key (max a c)]
  rcases le_total a c with hac | hac <;> rcases le_total b d with hbd | hbd <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, hac, hbd] <;> ring

/-- The overlap integrand is interval integrable on every interval. -/
lemma intervalIntegrable_cdf_mul_probAtLeast (Db Ds : ValueDistribution) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ cdf (Ds : Measure ℝ) t * Db.probAtLeast t) volume a b := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun
    ((cdf (Ds : Measure ℝ)).mono.measurable.mul
      (ValueDistribution.antitone_probAtLeast Db).measurable).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [Real.norm_eq_abs, abs_one]
  rw [abs_of_nonneg (mul_nonneg (cdf_nonneg _ t) (Db.probAtLeast_nonneg t))]
  exact (mul_le_of_le_one_left (Db.probAtLeast_nonneg t) (cdf_le_one _ t)).trans
    (Db.probAtLeast_le_one t)

namespace BilateralMechanism

variable {E : Environment} {M : BilateralMechanism}

/-! ## Expected transfers under efficiency -/

/-- **The buyer's expected payment** under incentive compatibility and efficiency. -/
theorem integral_buyerPay (hbic : M.IsBayesIC E) (heff : M.IsEfficient E) :
    ∫ v, M.buyerPay E v ∂(E.buyerLaw : Measure ℝ) =
      (∫ v, v * cdf (E.sellerLaw : Measure ℝ) v ∂(E.buyerLaw : Measure ℝ)) -
        M.buyerUtility E E.valueLow -
        ∫ t in E.valueLow..E.valueHigh,
          cdf (E.sellerLaw : Measure ℝ) t * E.buyerLaw.probAtLeast t := by
  have := hbic.2.1
  have horder := le_of_isSupportedOnInterval E.buyer_supported
  have h := ValueDistribution.expectedPayment_eq_integral_value_mul_q_sub_integral_tail
    E.buyerLaw (M.buyerProblem E) horder E.buyer_supported
  change ∫ v, M.buyerPay E v ∂(E.buyerLaw : Measure ℝ) =
    (∫ v, v * M.buyerTrade E v ∂(E.buyerLaw : Measure ℝ)) - M.buyerUtility E E.valueLow -
      ∫ t in E.valueLow..E.valueHigh, M.buyerTrade E t * E.buyerLaw.probAtLeast t at h
  have h₁ : ∫ v, v * M.buyerTrade E v ∂(E.buyerLaw : Measure ℝ) =
      ∫ v, v * cdf (E.sellerLaw : Measure ℝ) v ∂(E.buyerLaw : Measure ℝ) := by
    refine integral_congr_ae ?_
    filter_upwards [E.buyer_supported] with v hv
    rw [M.buyerTrade_eq_cdf E heff hv]
  have h₂ : ∫ t in E.valueLow..E.valueHigh, M.buyerTrade E t * E.buyerLaw.probAtLeast t =
      ∫ t in E.valueLow..E.valueHigh,
        cdf (E.sellerLaw : Measure ℝ) t * E.buyerLaw.probAtLeast t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le horder] at ht
    simp only
    rw [M.buyerTrade_eq_cdf E heff ht]
  rw [h, h₁, h₂]

/-- The seller's cost law reflected to the type `-c`. -/
def reflectedSellerLaw (E : Environment) : ValueDistribution :=
  E.sellerLaw.map (MeasurableEquiv.neg ℝ)

private lemma integral_reflectedSellerLaw (E : Environment) (f : ℝ → ℝ) :
    ∫ r, f r ∂(reflectedSellerLaw E : Measure ℝ) = ∫ c, f (-c) ∂(E.sellerLaw : Measure ℝ) := by
  rw [reflectedSellerLaw, ProbabilityMeasure.toMeasure_map,
    integral_map_equiv (MeasurableEquiv.neg ℝ) f]
  rfl

private lemma reflectedSellerLaw_supported (E : Environment) :
    (reflectedSellerLaw E).IsSupportedOnInterval (-E.costHigh) (-E.costLow) := by
  rw [ValueDistribution.IsSupportedOnInterval, reflectedSellerLaw,
    ProbabilityMeasure.toMeasure_map]
  refine (ae_map_iff (MeasurableEquiv.neg ℝ).measurable.aemeasurable measurableSet_Icc).2 ?_
  filter_upwards [E.seller_supported] with c hc
  exact ⟨neg_le_neg hc.2, neg_le_neg hc.1⟩

/-- The reflected seller's closed upper tail at `t` is the cost CDF at `-t`. -/
private lemma probAtLeast_reflectedSellerLaw (E : Environment) (t : ℝ) :
    (reflectedSellerLaw E).probAtLeast t = cdf (E.sellerLaw : Measure ℝ) (-t) := by
  rw [ValueDistribution.probAtLeast, ← ProbabilityMeasure.measureReal_eq_coe_coeFn, cdf_eq_real,
    reflectedSellerLaw, ProbabilityMeasure.toMeasure_map, measureReal_def,
    MeasurableEquiv.map_apply, measureReal_def]
  congr 2
  ext c
  exact le_neg

/-- **The seller's expected receipt** under incentive compatibility and efficiency. -/
theorem integral_sellerRecv (hbic : M.IsBayesIC E) (heff : M.IsEfficient E) :
    ∫ c, M.sellerRecv E c ∂(E.sellerLaw : Measure ℝ) =
      (∫ c, c * E.buyerLaw.probAtLeast c ∂(E.sellerLaw : Measure ℝ)) +
        M.sellerUtility E E.costHigh +
        ∫ t in E.costLow..E.costHigh,
          cdf (E.sellerLaw : Measure ℝ) t * E.buyerLaw.probAtLeast t := by
  have := hbic.2.2
  have hcorder := le_of_isSupportedOnInterval E.seller_supported
  have h := ValueDistribution.expectedPayment_eq_integral_value_mul_q_sub_integral_tail
    (reflectedSellerLaw E) (M.sellerProblem E) (neg_le_neg hcorder)
    (reflectedSellerLaw_supported E)
  change ∫ r, -M.sellerRecv E (-r) ∂(reflectedSellerLaw E : Measure ℝ) =
    (∫ r, r * M.sellerTrade E (-r) ∂(reflectedSellerLaw E : Measure ℝ)) -
      (M.sellerProblem E).U (-E.costHigh) -
      ∫ t in -E.costHigh..-E.costLow,
        M.sellerTrade E (-t) * (reflectedSellerLaw E).probAtLeast t at h
  rw [integral_reflectedSellerLaw, integral_reflectedSellerLaw, sellerProblem_U] at h
  simp only [neg_neg, integral_neg] at h
  have h₁ : ∫ c, -c * M.sellerTrade E c ∂(E.sellerLaw : Measure ℝ) =
      -∫ c, c * E.buyerLaw.probAtLeast c ∂(E.sellerLaw : Measure ℝ) := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [E.seller_supported] with c hc
    rw [M.sellerTrade_eq_probAtLeast E heff hc]
    ring
  have hflip := intervalIntegral.integral_comp_neg (a := -E.costHigh) (b := -E.costLow)
    (f := fun u ↦ M.sellerTrade E u * cdf (E.sellerLaw : Measure ℝ) u)
  simp only [neg_neg] at hflip
  have h₂ : ∫ t in -E.costHigh..-E.costLow,
        M.sellerTrade E (-t) * (reflectedSellerLaw E).probAtLeast t =
      ∫ t in E.costLow..E.costHigh,
        cdf (E.sellerLaw : Measure ℝ) t * E.buyerLaw.probAtLeast t := by
    simp_rw [probAtLeast_reflectedSellerLaw]
    rw [hflip]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hcorder] at ht
    simp only
    rw [M.sellerTrade_eq_probAtLeast E heff ht, mul_comm]
  rw [h₁, h₂] at h
  linarith

/-! ## The budget identity and the impossibility theorem -/

/-- **Budget identity.** Under Bayesian incentive compatibility and efficiency, the difference of
expected interim transfers, the buyer's expected payment minus the seller's expected receipt, is
minus the oriented interval integral of the cost CDF times the value tail from
`max valueLow costLow` to `min valueHigh costHigh`, minus the rents of the lowest buyer value and
the highest seller cost.

The integral is oriented, so the identity also applies to disjoint intervals. When every buyer
value exceeds every seller cost (`costHigh < valueLow`), the integrand is `1` between the bounds
and the integral term contributes the positive gap `valueLow - costHigh` before rents. -/
theorem budgetSurplus_eq (hbic : M.IsBayesIC E) (heff : M.IsEfficient E) :
    (∫ v, M.buyerPay E v ∂(E.buyerLaw : Measure ℝ)) -
        ∫ c, M.sellerRecv E c ∂(E.sellerLaw : Measure ℝ) =
      -(∫ t in max E.valueLow E.costLow..min E.valueHigh E.costHigh,
          cdf (E.sellerLaw : Measure ℝ) t * E.buyerLaw.probAtLeast t) -
        M.buyerUtility E E.valueLow - M.sellerUtility E E.costHigh := by
  have hb := isSupportedOnInterval_mono E.buyer_supported
    (min_le_left E.valueLow E.costLow) (le_max_left E.valueHigh E.costHigh)
  have hs := isSupportedOnInterval_mono E.seller_supported
    (min_le_right E.valueLow E.costLow) (le_max_right E.valueHigh E.costHigh)
  have hgains := integral_mul_cdf_sub_integral_mul_probAtLeast hb hs
  have hsplit := intervalIntegral_add_eq_hull_add_overlap
    (intervalIntegrable_cdf_mul_probAtLeast E.buyerLaw E.sellerLaw)
    E.valueLow E.valueHigh E.costLow E.costHigh
  rw [integral_buyerPay hbic heff, integral_sellerRecv hbic heff]
  linarith

/-- **The Myerson–Satterthwaite theorem** (Myerson and Satterthwaite 1983, §3, Corollary 1).
Suppose the interiors of the declared value and cost intervals intersect (`hv`, `hc`, `hlo`,
`hhi`), and the lower seller endpoint and the upper buyer endpoint are tight: `P(c ≤ t) > 0` for
every `t > costLow` and `P(v ≥ t) > 0` for every `t < valueHigh`. Then no mechanism is Bayesian
incentive compatible, interim individually rational, efficient and ex-ante budget balanced.
Efficiency trades at ties. -/
theorem myerson_satterthwaite (hv : E.valueLow < E.valueHigh) (hc : E.costLow < E.costHigh)
    (hlo : E.costLow < E.valueHigh) (hhi : E.valueLow < E.costHigh)
    (hcost : ∀ t, E.costLow < t → 0 < cdf (E.sellerLaw : Measure ℝ) t)
    (hvalue : ∀ t, t < E.valueHigh → 0 < E.buyerLaw.probAtLeast t) :
    ¬ (M.IsBayesIC E ∧ M.IsInterimIR E ∧ M.IsEfficient E ∧ M.IsExAnteBudgetBalanced E) := by
  rintro ⟨hbic, hir, heff, hbb⟩
  have hsurplus := budgetSurplus_eq hbic heff
  have hbal := M.integral_sellerRecv_le_integral_buyerPay E hbb
  obtain ⟨-, hirb, hirs⟩ := (M.isInterimIR_iff E).mp hir
  have hrb := hirb E.valueLow ⟨le_rfl, hv.le⟩
  have hrs := hirs E.costHigh ⟨hc.le, le_rfl⟩
  have hpos : 0 < ∫ t in max E.valueLow E.costLow..min E.valueHigh E.costHigh,
      cdf (E.sellerLaw : Measure ℝ) t * E.buyerLaw.probAtLeast t := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      (intervalIntegrable_cdf_mul_probAtLeast _ _ _ _) (fun t ht ↦ ?_)
      (max_lt (lt_min hv hhi) (lt_min hlo hc))
    exact mul_pos (hcost t ((le_max_right _ _).trans_lt ht.1))
      (hvalue t (ht.2.trans_le (min_le_left _ _)))
  linarith

end BilateralMechanism

end MathEconLib.BilateralTrade
