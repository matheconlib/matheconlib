/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

public import MathEconLib.Mechanism.BilateralTrade.MyersonSatterthwaite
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
* `postedPrice`: the posted price `1/2` balances the budget at every report profile, and it is not
  efficient, since it does not trade at value `1/4` and cost `0`.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open MathEconLib MathEconLib.BilateralTrade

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
