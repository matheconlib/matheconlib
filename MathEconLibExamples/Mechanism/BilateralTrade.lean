/-
Copyright (c) 2026 Arthur Freitas Ramos, Bradford Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, Bradford Cowgill
-/
module

public import MathEconLib.Mechanism.BilateralTrade.MyersonSatterthwaite
public import MathEconLib.Mechanism.Groves
public import MathEconLib.ValueDistribution.Uniform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Bilateral trade with uniform values and costs

Values and costs are independent and uniform on `[0, 1]`.

* `no_efficient_mechanism`: by the Myerson–Satterthwaite theorem, no mechanism is Bayesian
  incentive compatible, interim individually rational, efficient and ex-ante budget balanced.
* `budgetSurplus_eq_neg_one_sixth`: an efficient Bayesian incentive compatible mechanism that leaves
  the lowest buyer value and the highest seller cost with zero rent runs an expected deficit of
  exactly `∫₀¹ t (1 - t) dt = 1/6`.
* `grovesTrade`: efficient trade via zero-offset Groves transfers realizes that deficit. The
  buyer pays the reported cost and the seller receives the reported value whenever they trade.
* `postedPrice`: the posted price `1/2` balances the budget at every report profile, and it is not
  efficient, since it does not trade at value `1/4` and cost `0`.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open MathEconLib MathEconLib.BilateralTrade
open MathEconLib.Mechanism (DirectMechanism QuasilinearEnvironment)

namespace MathEconLibExamples.Mechanism.BilateralTrade

/-- The uniform law on `[0, 1]`. -/
abbrev unitLaw : ValueDistribution := ValueDistribution.uniformInterval 0 1 zero_lt_one

/-- Independent uniform values and costs on `[0, 1]`. -/
def env : Environment where
  buyerLaw := unitLaw
  sellerLaw := unitLaw
  valueLow := 0
  valueHigh := 1
  costLow := 0
  costHigh := 1
  buyer_supported := ValueDistribution.uniformInterval_supported 0 1 zero_lt_one
  seller_supported := ValueDistribution.uniformInterval_supported 0 1 zero_lt_one

lemma cdf_unitLaw {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    cdf (unitLaw : Measure ℝ) t = t := by
  rw [ValueDistribution.uniformInterval_cdf 0 1 zero_lt_one t ht]
  ring

lemma probAtLeast_unitLaw {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    unitLaw.probAtLeast t = 1 - t := by
  rw [ValueDistribution.uniformInterval_probAtLeast 0 1 zero_lt_one t ht]
  ring

lemma cdf_unitLaw_pos {t : ℝ} (ht : 0 < t) : 0 < cdf (unitLaw : Measure ℝ) t := by
  rcases le_total t 1 with h | h
  · rw [cdf_unitLaw ⟨ht.le, h⟩]
    exact ht
  · have := monotone_cdf (unitLaw : Measure ℝ) h
    rw [cdf_unitLaw ⟨zero_le_one, le_rfl⟩] at this
    linarith

lemma probAtLeast_unitLaw_pos {t : ℝ} (ht : t < 1) : 0 < unitLaw.probAtLeast t := by
  rcases le_total 0 t with h | h
  · rw [probAtLeast_unitLaw ⟨h, ht.le⟩]
    linarith
  · have := unitLaw.antitone_probAtLeast h
    rw [probAtLeast_unitLaw ⟨le_rfl, zero_le_one⟩] at this
    linarith

/-- **Myerson–Satterthwaite with uniform values and costs.** -/
theorem no_efficient_mechanism (M : BilateralMechanism) :
    ¬ (M.IsBayesIC env ∧ M.IsInterimIR env ∧ M.IsEfficient env ∧
      M.IsExAnteBudgetBalanced env) :=
  BilateralMechanism.myerson_satterthwaite zero_lt_one zero_lt_one zero_lt_one zero_lt_one
    (fun _ ht ↦ cdf_unitLaw_pos ht) (fun _ ht ↦ probAtLeast_unitLaw_pos ht)

/-- The overlap integral for uniform values and costs is `1/6`. -/
lemma overlap_integral :
    ∫ t in max env.valueLow env.costLow..min env.valueHigh env.costHigh,
        cdf (env.sellerLaw : Measure ℝ) t * env.buyerLaw.probAtLeast t = 1 / 6 := by
  change ∫ t in max (0 : ℝ) 0..min 1 1, cdf (unitLaw : Measure ℝ) t * unitLaw.probAtLeast t = _
  rw [max_self, min_self]
  have h : ∫ t in (0 : ℝ)..1, cdf (unitLaw : Measure ℝ) t * unitLaw.probAtLeast t =
      ∫ t in (0 : ℝ)..1, (t - t ^ 2) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    simp only
    rw [cdf_unitLaw ht, probAtLeast_unitLaw ht]
    ring
  rw [h, intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _)
    ((continuous_pow 2).intervalIntegrable _ _),
    integral_id, integral_pow]
  norm_num

/-- **The uniform deficit.** An efficient Bayesian incentive compatible mechanism that leaves the
lowest buyer value and the highest seller cost with zero rent loses `1/6` in expectation. -/
theorem budgetSurplus_eq_neg_one_sixth (M : BilateralMechanism) (hbic : M.IsBayesIC env)
    (heff : M.IsEfficient env) (hb : M.buyerUtility env 0 = 0)
    (hs : M.sellerUtility env 1 = 0) :
    (∫ v, M.buyerPay env v ∂(env.buyerLaw : Measure ℝ)) -
        ∫ c, M.sellerRecv env c ∂(env.sellerLaw : Measure ℝ) = -(1 / 6) := by
  have h := BilateralMechanism.budgetSurplus_eq hbic heff
  rw [overlap_integral] at h
  change _ = _ - M.buyerUtility env 0 - M.sellerUtility env 1 at h
  rw [h, hb, hs]
  ring

/-! ## Efficient trade with Groves transfers -/

/-- The buyer (agent `0`) values trade at `v * q`, and the seller (agent `1`) at `-(c * q)`,
where `q` is the probability of trade. -/
def grovesEnvironment : QuasilinearEnvironment (Fin 2) (fun _ ↦ ℝ) ℝ :=
  .ofPrivate fun i t q ↦ if i = 0 then t * q else -(t * q)

/-- Choose trade whenever the buyer's report covers the seller's reported cost. -/
def grovesOutcome (r : Fin 2 → ℝ) : ℝ := if r 1 ≤ r 0 then 1 else 0

/-- A report profile with the buyer's value at index `0` and the seller's cost at index `1`. -/
def grovesReports (v c : ℝ) (i : Fin 2) : ℝ := if i = 0 then v else c

/-- Select efficient trade and give each trader the other's reported welfare. -/
def grovesMechanism : DirectMechanism (Fin 2) (fun _ ↦ ℝ) ℝ :=
  DirectMechanism.Quasilinear.groves grovesEnvironment grovesOutcome (fun _ _ ↦ 0)

private theorem totalValue_grovesEnvironment (r : Fin 2 → ℝ) (q : ℝ) :
    grovesEnvironment.totalValue r q = (r 0 - r 1) * q := by
  rw [sub_mul, sub_eq_add_neg]
  simp [grovesEnvironment, Fin.sum_univ_two]

private theorem grovesOutcome_mem (r : Fin 2 → ℝ) : grovesOutcome r ∈ Icc (0 : ℝ) 1 := by
  unfold grovesOutcome
  split_ifs <;> norm_num

/-- Truthful reporting in the Groves mechanism is a dominant strategy, even for reports outside
the uniform type interval. -/
theorem grovesMechanism_isDSIC : DirectMechanism.IsDSIC grovesEnvironment grovesMechanism := by
  apply DirectMechanism.Quasilinear.isDSIC_groves _ _ _ (Icc (0 : ℝ) 1)
    (QuasilinearEnvironment.isPrivateValues_ofPrivate _)
  · rw [DirectMechanism.isTotalValueMaximizingOn_iff]
    intro r
    refine ⟨grovesOutcome_mem r, fun q hq ↦ ?_⟩
    change grovesEnvironment.totalValue r q ≤ grovesEnvironment.totalValue r (grovesOutcome r)
    rw [totalValue_grovesEnvironment, totalValue_grovesEnvironment]
    unfold grovesOutcome
    split_ifs with h
    · exact mul_le_mul_of_nonneg_left hq.2 (sub_nonneg.mpr h)
    · simpa only [mul_zero] using
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge h)) hq.1
  · intros
    rfl

/-- View the Groves mechanism as bilateral trade, recording the buyer's payment and the seller's
receipt with the sign convention of `BilateralMechanism`. -/
def grovesTrade : BilateralMechanism where
  trade v c := grovesMechanism.outcome (grovesReports v c)
  trade_mem v c := by exact grovesOutcome_mem (grovesReports v c)
  buyerPayment v c := grovesMechanism.payment 0 (grovesReports v c)
  sellerReceipt v c := grovesMechanism.transfer 1 (grovesReports v c)

/-- The allocation trades exactly when reported value covers reported cost, including ties. -/
theorem grovesTrade_trade (v c : ℝ) : grovesTrade.trade v c = if c ≤ v then 1 else 0 := by
  change grovesOutcome (grovesReports v c) = _
  simp [grovesOutcome, grovesReports]

/-- The buyer pays the cost reported by the seller when trade occurs. -/
theorem grovesTrade_buyerPayment (v c : ℝ) :
    grovesTrade.buyerPayment v c = c * grovesTrade.trade v c := by
  change grovesMechanism.payment 0 (grovesReports v c) = c * grovesOutcome (grovesReports v c)
  rw [grovesMechanism, DirectMechanism.Quasilinear.payment_groves]
  norm_num [grovesEnvironment, QuasilinearEnvironment.welfareExcl, Finset.univ_fin2, grovesReports]

/-- The seller receives the value reported by the buyer when trade occurs. -/
theorem grovesTrade_sellerReceipt (v c : ℝ) :
    grovesTrade.sellerReceipt v c = v * grovesTrade.trade v c := by
  change grovesMechanism.transfer 1 (grovesReports v c) = v * grovesOutcome (grovesReports v c)
  norm_num [grovesMechanism, DirectMechanism.Quasilinear.groves, grovesEnvironment,
    QuasilinearEnvironment.welfareExcl, Finset.univ_fin2, grovesReports]

/-- The Groves mechanism trades exactly when value is at least cost. -/
theorem grovesTrade_isEfficient : grovesTrade.IsEfficient env :=
  fun v _ c _ ↦ grovesTrade_trade v c

private theorem update_reports_buyer (v r c : ℝ) :
    Function.update (grovesReports r c) 0 v = grovesReports v c := by
  ext i
  fin_cases i <;> simp [grovesReports]

private theorem update_reports_seller (v c r : ℝ) :
    Function.update (grovesReports v r) 1 c = grovesReports v c := by
  ext i
  fin_cases i <;> simp [grovesReports]

private theorem buyer_grovesUtility (v r c : ℝ) :
    grovesEnvironment.utility grovesMechanism 0 (grovesReports v c) (grovesReports r c) =
      (v - c) * grovesTrade.trade r c := by
  rw [QuasilinearEnvironment.utility_eq_value_sub_payment, sub_mul]
  change v * grovesTrade.trade r c - grovesTrade.buyerPayment r c = _
  rw [grovesTrade_buyerPayment]

private theorem seller_grovesUtility (v c r : ℝ) :
    grovesEnvironment.utility grovesMechanism 1 (grovesReports v c) (grovesReports v r) =
      (v - c) * grovesTrade.trade v r := by
  rw [QuasilinearEnvironment.utility_eq_value_add_transfer, sub_mul]
  change -(c * grovesTrade.trade v r) + grovesTrade.sellerReceipt v r = _
  rw [grovesTrade_sellerReceipt]
  ring

private theorem integrable_buyerTrade_mul (r : ℝ) {f : ℝ → ℝ}
    (hf : Integrable f (env.sellerLaw : Measure ℝ)) :
    Integrable (fun c ↦ f c * grovesTrade.trade r c) (env.sellerLaw : Measure ℝ) := by
  refine (hf.indicator (s := Iic r) measurableSet_Iic).congr (.of_forall fun c ↦ ?_)
  by_cases hc : c ≤ r <;> simp [grovesTrade_trade, hc]

private theorem integrable_sellerTrade_mul (r : ℝ) {f : ℝ → ℝ}
    (hf : Integrable f (env.buyerLaw : Measure ℝ)) :
    Integrable (fun v ↦ f v * grovesTrade.trade v r) (env.buyerLaw : Measure ℝ) := by
  refine (hf.indicator (s := Ici r) measurableSet_Ici).congr (.of_forall fun v ↦ ?_)
  by_cases hv : r ≤ v <;> simp [grovesTrade_trade, hv]

private theorem buyerInterimPayoff (v r : ℝ) :
    v * grovesTrade.buyerTrade env r - grovesTrade.buyerPay env r =
      ∫ c, (v - c) * grovesTrade.trade r c ∂(env.sellerLaw : Measure ℝ) := by
  simp only [BilateralMechanism.buyerTrade, BilateralMechanism.buyerPay, grovesTrade_buyerPayment]
  rw [← integral_const_mul, ← integral_sub (integrable_buyerTrade_mul r (integrable_const v))
    (integrable_buyerTrade_mul r (integrable_id_of_isSupportedOnInterval env.seller_supported))]
  simp only [sub_mul]

private theorem sellerInterimPayoff (c r : ℝ) :
    grovesTrade.sellerRecv env r - c * grovesTrade.sellerTrade env r =
      ∫ v, (v - c) * grovesTrade.trade v r ∂(env.buyerLaw : Measure ℝ) := by
  simp only [BilateralMechanism.sellerTrade, BilateralMechanism.sellerRecv,
    grovesTrade_sellerReceipt]
  rw [← integral_const_mul, ← integral_sub
    (integrable_sellerTrade_mul r (integrable_id_of_isSupportedOnInterval env.buyer_supported))
    (integrable_sellerTrade_mul r (integrable_const c))]
  simp only [sub_mul]

/-- Taking expectations of the dominant-strategy inequalities gives Bayesian incentive
compatibility. -/
theorem grovesTrade_isBayesIC : grovesTrade.IsBayesIC env := by
  rw [BilateralMechanism.isBayesIC_iff]
  constructor
  · intro v _ r _
    rw [buyerInterimPayoff, buyerInterimPayoff]
    have h := (integrable_const v).sub (integrable_id_of_isSupportedOnInterval env.seller_supported)
    refine integral_mono (integrable_buyerTrade_mul r h) (integrable_buyerTrade_mul v h) fun c ↦ ?_
    have hDSIC := grovesMechanism_isDSIC 0 (grovesReports v c) (grovesReports r c)
    change _ ≤ grovesEnvironment.utility grovesMechanism 0 (grovesReports v c)
      (Function.update (grovesReports r c) 0 v) at hDSIC
    simpa only [update_reports_buyer, buyer_grovesUtility] using hDSIC
  · intro c _ r _
    rw [sellerInterimPayoff, sellerInterimPayoff]
    have h := (integrable_id_of_isSupportedOnInterval env.buyer_supported).sub (integrable_const c)
    refine integral_mono (integrable_sellerTrade_mul r h) (integrable_sellerTrade_mul c h)
      fun v ↦ ?_
    have hDSIC := grovesMechanism_isDSIC 1 (grovesReports v c) (grovesReports v r)
    change _ ≤ grovesEnvironment.utility grovesMechanism 1 (grovesReports v c)
      (Function.update (grovesReports v r) 1 c) at hDSIC
    simpa only [update_reports_seller, seller_grovesUtility] using hDSIC

private theorem grovesTrade_truthfulPayoff_nonneg (v c : ℝ) :
    0 ≤ (v - c) * grovesTrade.trade v c := by
  by_cases h : c ≤ v <;> simp [grovesTrade_trade, h, sub_nonneg]

/-- Both traders have nonnegative interim utility on their entire type intervals. -/
theorem grovesTrade_isInterimIR : grovesTrade.IsInterimIR env := by
  rw [BilateralMechanism.isInterimIR_iff]
  constructor
  · intro v _
    rw [BilateralMechanism.buyerUtility, buyerInterimPayoff]
    exact integral_nonneg (grovesTrade_truthfulPayoff_nonneg v)
  · intro c _
    rw [BilateralMechanism.sellerUtility, sellerInterimPayoff]
    exact integral_nonneg fun v ↦ grovesTrade_truthfulPayoff_nonneg v c

/-- The lowest buyer value earns zero interim rent. -/
theorem grovesTrade_buyerUtility_zero : grovesTrade.buyerUtility env 0 = 0 := by
  rw [BilateralMechanism.buyerUtility, buyerInterimPayoff]
  apply integral_eq_zero_of_ae
  filter_upwards [env.seller_supported] with c hc
  change 0 ≤ c ∧ c ≤ 1 at hc
  by_cases h : c ≤ 0
  · simp [le_antisymm h hc.1]
  · simp [grovesTrade_trade, h]

/-- The highest seller cost earns zero interim rent. -/
theorem grovesTrade_sellerUtility_one : grovesTrade.sellerUtility env 1 = 0 := by
  rw [BilateralMechanism.sellerUtility, sellerInterimPayoff]
  apply integral_eq_zero_of_ae
  filter_upwards [env.buyer_supported] with v hv
  change 0 ≤ v ∧ v ≤ 1 at hv
  by_cases h : 1 ≤ v
  · simp [le_antisymm hv.2 h]
  · simp [grovesTrade_trade, h]

/-- Efficient Groves trade realizes the uniform deficit of `1/6`. -/
theorem grovesTrade_budgetSurplus_eq_neg_one_sixth :
    (∫ v, grovesTrade.buyerPay env v ∂(env.buyerLaw : Measure ℝ)) -
        ∫ c, grovesTrade.sellerRecv env c ∂(env.sellerLaw : Measure ℝ) = -(1 / 6) :=
  budgetSurplus_eq_neg_one_sixth grovesTrade grovesTrade_isBayesIC grovesTrade_isEfficient
    grovesTrade_buyerUtility_zero grovesTrade_sellerUtility_one

private theorem integrable_trade_mul {f : ℝ × ℝ → ℝ}
    (hf : Integrable f ((env.buyerLaw : Measure ℝ).prod env.sellerLaw)) :
    Integrable (fun p ↦ f p * grovesTrade.trade p.1 p.2)
      ((env.buyerLaw : Measure ℝ).prod env.sellerLaw) := by
  have h : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
    measurableSet_le measurable_snd measurable_fst
  refine (hf.indicator h).congr (.of_forall fun p ↦ ?_)
  by_cases hp : p.2 ≤ p.1 <;> simp [grovesTrade_trade, hp]

/-- The expected surplus under the joint law of values and costs is `-1/6`. Both transfer
schedules are integrable, so Fubini identifies joint surplus with the interim calculation. -/
theorem grovesTrade_expectedSurplus_eq_neg_one_sixth :
    ∫ p : ℝ × ℝ, (grovesTrade.buyerPayment p.1 p.2 - grovesTrade.sellerReceipt p.1 p.2)
      ∂((env.buyerLaw : Measure ℝ).prod env.sellerLaw) = -(1 / 6) := by
  have hb : Integrable (fun p : ℝ × ℝ ↦ grovesTrade.buyerPayment p.1 p.2)
      ((env.buyerLaw : Measure ℝ).prod env.sellerLaw) := by
    simp only [grovesTrade_buyerPayment]
    exact integrable_trade_mul
      ((integrable_id_of_isSupportedOnInterval env.seller_supported).comp_snd _)
  have hs : Integrable (fun p : ℝ × ℝ ↦ grovesTrade.sellerReceipt p.1 p.2)
      ((env.buyerLaw : Measure ℝ).prod env.sellerLaw) := by
    simp only [grovesTrade_sellerReceipt]
    exact integrable_trade_mul
      ((integrable_id_of_isSupportedOnInterval env.buyer_supported).comp_fst _)
  rw [integral_sub hb hs, integral_prod _ hb, integral_prod_symm _ hs]
  exact grovesTrade_budgetSurplus_eq_neg_one_sixth

/-! ## Posted price -/

/-- The **posted price** `1/2`: trade exactly when `c ≤ 1/2 ≤ v`, with the buyer paying and the
seller receiving the price on trade. -/
def postedPrice : BilateralMechanism where
  trade v c := if c ≤ 1 / 2 ∧ 1 / 2 ≤ v then 1 else 0
  trade_mem v c := by split_ifs <;> norm_num
  buyerPayment v c := if c ≤ 1 / 2 ∧ 1 / 2 ≤ v then 1 / 2 else 0
  sellerReceipt v c := if c ≤ 1 / 2 ∧ 1 / 2 ≤ v then 1 / 2 else 0

/-- The posted price balances the budget at every report profile. -/
theorem postedPrice_balanced (v c : ℝ) :
    postedPrice.buyerPayment v c = postedPrice.sellerReceipt v c := rfl

/-- The posted price is not efficient: at value `1/4` and cost `0` trade is efficient but does
not happen. -/
theorem postedPrice_not_efficient : ¬ postedPrice.IsEfficient env := by
  intro h
  have := h (1 / 4) (show (1 / 4 : ℝ) ∈ Icc 0 1 by norm_num) 0
    (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
  norm_num [postedPrice] at this

end MathEconLibExamples.Mechanism.BilateralTrade
