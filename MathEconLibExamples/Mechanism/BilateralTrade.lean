/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

public import MathEconLib.Mechanism.BilateralTrade.MyersonSatterthwaite
public import MathEconLib.ValueDistribution.Uniform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-!
# Bilateral trade with uniform values and costs

Values and costs are independent and uniform on `[0, 1]`.

* `no_efficient_mechanism`: by the Myerson–Satterthwaite theorem, no mechanism is Bayesian
  incentive compatible, interim individually rational, efficient and ex-ante budget balanced.
* `budgetSurplus_eq_neg_one_sixth`: an efficient Bayesian incentive compatible mechanism that leaves
  the lowest buyer value and the highest seller cost with zero rent runs an expected deficit of
  exactly `∫₀¹ t (1 - t) dt = 1/6`.
* `postedPrice_boundary`: the posted price `1/2` satisfies the other three properties. Truthful
  reporting is optimal against each opponent report, so it is Bayesian incentive compatible, both
  traders are interim individually rational, and it is ex-ante budget balanced, since it balances
  the budget at every report profile. It is not efficient, since it does not trade at value `1/4`
  and cost `0`.
* `divergentPayment`: a buyer payment of `c⁻¹` at the probability-zero report `v = 1`. Its Bochner
  interim payment is zero, so the buyer's reduced problem alone accepts it
  (`divergentPayment_buyerProblem`), but the interim-integrability guard rejects it, so it is
  neither Bayesian incentive compatible nor interim individually rational.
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

/-- Truthful reporting is optimal for the buyer against each seller report. -/
theorem postedPrice_buyer_truthful (v v' c : ℝ) :
    v * postedPrice.trade v' c - postedPrice.buyerPayment v' c ≤
      v * postedPrice.trade v c - postedPrice.buyerPayment v c := by
  by_cases hc : c ≤ 1 / 2 <;> by_cases hv : 1 / 2 ≤ v <;> by_cases hv' : 1 / 2 ≤ v' <;>
    simp only [postedPrice, hc, hv, hv', and_self, and_false, false_and, ↓reduceIte] <;>
    linarith

/-- Truthful reporting is optimal for the seller against each buyer report. -/
theorem postedPrice_seller_truthful (v c c' : ℝ) :
    postedPrice.sellerReceipt v c' - c * postedPrice.trade v c' ≤
      postedPrice.sellerReceipt v c - c * postedPrice.trade v c := by
  by_cases hv : 1 / 2 ≤ v <;> by_cases hc : c ≤ 1 / 2 <;> by_cases hc' : c' ≤ 1 / 2 <;>
    simp only [postedPrice, hv, hc, hc', and_self, and_false, false_and, ↓reduceIte] <;>
    linarith

/-- The truthful buyer's ex-post payoff is nonnegative. -/
theorem postedPrice_buyer_nonneg (v c : ℝ) :
    0 ≤ v * postedPrice.trade v c - postedPrice.buyerPayment v c := by
  by_cases hc : c ≤ 1 / 2 <;> by_cases hv : 1 / 2 ≤ v <;>
    simp only [postedPrice, hc, hv, and_self, and_false, false_and, ↓reduceIte] <;> linarith

/-- The truthful seller's ex-post payoff is nonnegative. -/
theorem postedPrice_seller_nonneg (v c : ℝ) :
    0 ≤ postedPrice.sellerReceipt v c - c * postedPrice.trade v c := by
  by_cases hv : 1 / 2 ≤ v <;> by_cases hc : c ≤ 1 / 2 <;>
    simp only [postedPrice, hv, hc, and_self, and_false, false_and, ↓reduceIte] <;> linarith

/-- The posted-price trade event is measurable in the report profile. -/
private lemma measurable_postedSchedule (a : ℝ) :
    Measurable fun x : ℝ × ℝ ↦ if x.2 ≤ 1 / 2 ∧ 1 / 2 ≤ x.1 then a else 0 :=
  Measurable.ite ((measurableSet_le measurable_snd measurable_const).inter
    (measurableSet_le measurable_const measurable_fst)) measurable_const measurable_const

/-- A posted-price schedule, composed with a measurable map into report profiles, is integrable
under a finite measure. -/
private lemma integrable_postedSchedule {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (a : ℝ) (g : α → ℝ × ℝ) (hg : Measurable g) :
    Integrable (fun t ↦ if (g t).2 ≤ 1 / 2 ∧ 1 / 2 ≤ (g t).1 then a else 0) μ :=
  Integrable.of_bound ((measurable_postedSchedule a).comp hg).aestronglyMeasurable |a|
    (Filter.Eventually.of_forall fun t ↦ by split_ifs <;> simp)

/-- The posted price has integrable trade and transfer slices at every report. -/
theorem postedPrice_isInterimIntegrable : postedPrice.IsInterimIntegrable env where
  buyer v _ :=
    ⟨integrable_postedSchedule _ 1 (fun c ↦ (v, c)) (measurable_const.prodMk measurable_id),
      integrable_postedSchedule _ (1 / 2) (fun c ↦ (v, c)) (measurable_const.prodMk measurable_id)⟩
  seller c _ :=
    ⟨integrable_postedSchedule _ 1 (fun v ↦ (v, c)) (measurable_id.prodMk measurable_const),
      integrable_postedSchedule _ (1 / 2) (fun v ↦ (v, c)) (measurable_id.prodMk measurable_const)⟩

/-- The posted price is Bayesian incentive compatible: truthful reporting is optimal against each
opponent report, hence in expectation. -/
theorem postedPrice_isBayesIC : postedPrice.IsBayesIC env := by
  have hI := postedPrice_isInterimIntegrable
  refine (postedPrice.isBayesIC_iff env).mpr ⟨hI, fun v hv v' hv' ↦ ?_, fun c hc c' hc' ↦ ?_⟩
  · change (postedPrice.buyerProblem env).payoff v v' ≤ (postedPrice.buyerProblem env).payoff v v
    rw [BilateralMechanism.buyerProblem_payoff_eq_integral hI hv',
      BilateralMechanism.buyerProblem_payoff_eq_integral hI hv]
    exact integral_mono (((hI.buyer v' hv').1.const_mul v).sub (hI.buyer v' hv').2)
      (((hI.buyer v hv).1.const_mul v).sub (hI.buyer v hv).2)
      fun c ↦ postedPrice_buyer_truthful v v' c
  · rw [← BilateralMechanism.sellerProblem_payoff, ← BilateralMechanism.sellerProblem_payoff,
      BilateralMechanism.sellerProblem_payoff_eq_integral hI hc',
      BilateralMechanism.sellerProblem_payoff_eq_integral hI hc]
    exact integral_mono ((hI.seller c' hc').2.sub ((hI.seller c' hc').1.const_mul c))
      ((hI.seller c hc).2.sub ((hI.seller c hc).1.const_mul c))
      fun v ↦ postedPrice_seller_truthful v c c'

/-- Both traders are interim individually rational under the posted price. -/
theorem postedPrice_isInterimIR : postedPrice.IsInterimIR env := by
  have hI := postedPrice_isInterimIntegrable
  refine (postedPrice.isInterimIR_iff env).mpr ⟨hI, fun v hv ↦ ?_, fun c hc ↦ ?_⟩
  · change 0 ≤ (postedPrice.buyerProblem env).payoff v v
    rw [BilateralMechanism.buyerProblem_payoff_eq_integral hI hv]
    exact integral_nonneg fun c ↦ postedPrice_buyer_nonneg v c
  · rw [BilateralMechanism.sellerUtility, ← BilateralMechanism.sellerProblem_payoff,
      BilateralMechanism.sellerProblem_payoff_eq_integral hI hc]
    exact integral_nonneg fun v ↦ postedPrice_seller_nonneg v c

/-- The posted price is ex-ante budget balanced. -/
theorem postedPrice_isExAnteBudgetBalanced : postedPrice.IsExAnteBudgetBalanced env := by
  refine ⟨integrable_postedSchedule _ (1 / 2) id measurable_id,
    integrable_postedSchedule _ (1 / 2) id measurable_id, ?_⟩
  simp_rw [postedPrice_balanced, sub_self, integral_zero, le_refl]

/-- **The posted price is the boundary case.** It satisfies every Myerson–Satterthwaite property
except efficiency. -/
theorem postedPrice_boundary :
    postedPrice.IsBayesIC env ∧ postedPrice.IsInterimIR env ∧
      postedPrice.IsExAnteBudgetBalanced env ∧ ¬ postedPrice.IsEfficient env :=
  ⟨postedPrice_isBayesIC, postedPrice_isInterimIR, postedPrice_isExAnteBudgetBalanced,
    postedPrice_not_efficient⟩

/-! ## A divergent payment at a probability-zero report -/

/-- `c ↦ c⁻¹` is not integrable against the uniform law on `[0, 1]`. -/
lemma not_integrable_inv_unitLaw : ¬ Integrable (fun c : ℝ ↦ c⁻¹) (unitLaw : Measure ℝ) := by
  intro h
  change Integrable _ (ProbabilityTheory.cond volume (Icc (0 : ℝ) 1)) at h
  rw [ProbabilityTheory.cond, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, inv_one,
    one_smul] at h
  have hii : IntervalIntegrable (fun c : ℝ ↦ c⁻¹) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (IntegrableOn.mono_set (t := Icc 0 1) h Ioc_subset_Icc_self)
  rw [intervalIntegrable_inv_iff] at hii
  simp at hii

/-- No trade, no receipt, and a buyer payment of `c⁻¹` at the probability-zero report `v = 1`. -/
def divergentPayment : BilateralMechanism where
  trade _ _ := 0
  trade_mem _ _ := ⟨le_rfl, zero_le_one⟩
  buyerPayment v c := if v = 1 then c⁻¹ else 0
  sellerReceipt _ _ := 0

private lemma divergentPayment_buyerPayment_one :
    (fun c ↦ divergentPayment.buyerPayment 1 c) = fun c : ℝ ↦ c⁻¹ := by
  funext c
  simp [divergentPayment]

/-- The unguarded reduced form reads the divergent payment as a zero interim payment. -/
theorem divergentPayment_buyerPay (v : ℝ) : divergentPayment.buyerPay env v = 0 := by
  rw [BilateralMechanism.buyerPay]
  by_cases hv : v = 1
  · subst hv
    rw [divergentPayment_buyerPayment_one]
    exact integral_undef not_integrable_inv_unitLaw
  · simp [divergentPayment, hv]

/-- So the buyer's reduced problem alone accepts it: it passes type-deviation incentive
compatibility and individual rationality. -/
theorem divergentPayment_buyerProblem :
    SingleParameterProblem.HasTypeDeviationIC (divergentPayment.buyerProblem env) ∧
      (divergentPayment.buyerProblem env).IsIndividuallyRational := by
  have hq (v : ℝ) : divergentPayment.buyerTrade env v = 0 := by
    simp [BilateralMechanism.buyerTrade, divergentPayment]
  refine ⟨⟨fun v _ v' _ ↦ ?_⟩, fun v _ ↦ ?_⟩
  · change v * divergentPayment.buyerTrade env v' - divergentPayment.buyerPay env v' ≤
      v * divergentPayment.buyerTrade env v - divergentPayment.buyerPay env v
    simp [hq, divergentPayment_buyerPay]
  · change 0 ≤ v * divergentPayment.buyerTrade env v - divergentPayment.buyerPay env v
    simp [hq, divergentPayment_buyerPay]

/-- The guard rejects the divergent payment. -/
theorem divergentPayment_not_isInterimIntegrable :
    ¬ divergentPayment.IsInterimIntegrable env := fun h ↦ by
  have := (h.buyer 1 (show (1 : ℝ) ∈ Icc 0 1 by norm_num)).2
  rw [divergentPayment_buyerPayment_one] at this
  exact not_integrable_inv_unitLaw this

/-- Hence the divergent payment is neither Bayesian incentive compatible nor interim
individually rational. -/
theorem divergentPayment_not_isBayesIC_not_isInterimIR :
    ¬ divergentPayment.IsBayesIC env ∧ ¬ divergentPayment.IsInterimIR env :=
  ⟨fun h ↦ divergentPayment_not_isInterimIntegrable h.1,
    fun h ↦ divergentPayment_not_isInterimIntegrable h.1⟩

end MathEconLibExamples.Mechanism.BilateralTrade
