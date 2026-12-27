/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Mechanism.BilateralTrade.Compatibility
public import MathEconLib.Mechanism.ExpectedExternality
public import MathEconLibExamples.Mechanism.BilateralTrade

/-!
# AGV for uniform bilateral trade

The buyer's value and the seller's cost are independent and uniform on `[0, 1]`.
The AGV mechanism trades when the reported cost is at most the reported value, is Bayesian
incentive compatible for all types and reports in the closed unit intervals, and balances
transfers at every report profile. The lowest buyer's interim utility plus the highest-cost
seller's interim utility is `-1 / 6`. At least one of these types has utility below its zero
outside option.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.Mechanism.BilateralTradeAGV

open MeasureTheory Set
open MathEconLib.BilateralTrade MathEconLib.GameTheory.BayesianPrior
open MathEconLib.Mechanism MathEconLib.Mechanism.DirectMechanism
open MathEconLib.Mechanism.DirectMechanism.Quasilinear
open scoped BigOperators

open BilateralTrade (env overlap_integral)
open Equiv (boolArrowEquivProd)

/-- Trade with certainty when the reported cost does not exceed the reported value. -/
def efficientTrade (r : Bool → ℝ) : Set.Icc (0 : ℝ) 1 :=
  ⟨if r true ≤ r false then 1 else 0, by split_ifs <;> norm_num⟩

/-- The AGV mechanism on the shared quasilinear bilateral-trade environment. -/
def agvMechanism : DirectMechanism Bool (fun _ ↦ ℝ) (Set.Icc (0 : ℝ) 1) :=
  agv tradeEnvironment env.prior efficientTrade

/-- The AGV allocation and transfers expressed as a buyer payment and a seller receipt. -/
def mechanism : BilateralMechanism where
  trade v c := efficientTrade ((boolArrowEquivProd ℝ).symm (v, c))
  trade_mem v c := (efficientTrade ((boolArrowEquivProd ℝ).symm (v, c))).property
  buyerPayment v c := -agvMechanism.transfer false ((boolArrowEquivProd ℝ).symm (v, c))
  sellerReceipt v c := agvMechanism.transfer true ((boolArrowEquivProd ℝ).symm (v, c))

/-- The bilateral schedules recover the shared AGV mechanism. -/
theorem toDirectMechanism_eq : mechanism.toDirectMechanism = agvMechanism := by
  have hprofile (r : Bool → ℝ) : (boolArrowEquivProd ℝ).symm (r false, r true) = r :=
    (boolArrowEquivProd ℝ).symm_apply_apply r
  apply MathEconLib.Mechanism.ext
  · funext r
    apply Subtype.ext
    change (efficientTrade ((boolArrowEquivProd ℝ).symm (r false, r true)) : ℝ) = efficientTrade r
    rw [hprofile]
  · funext i r
    cases i
    · change -(-agvMechanism.transfer false ((boolArrowEquivProd ℝ).symm (r false, r true))) = _
      rw [neg_neg, hprofile]
    · change agvMechanism.transfer true ((boolArrowEquivProd ℝ).symm (r false, r true)) = _
      rw [hprofile]

/-- Trade occurs exactly when the seller's cost is at most the buyer's value, including ties. -/
theorem isEfficient : mechanism.IsEfficient env := by
  intro v _ c _
  rfl

/-- The buyer's payment equals the seller's receipt at every report pair. -/
theorem buyerPayment_eq_sellerReceipt (v c : ℝ) :
    mechanism.buyerPayment v c = mechanism.sellerReceipt v c := by
  have h := isBudgetBalanced_agv tradeEnvironment env.prior efficientTrade
    ((boolArrowEquivProd ℝ).symm (v, c))
  rw [Fintype.sum_bool] at h
  exact neg_eq_of_add_eq_zero_left h

private theorem measurable_efficientTrade {X : Type*} [MeasurableSpace X] {r : X → Bool → ℝ}
    (hr : Measurable r) : Measurable (fun x ↦ (efficientTrade (r x) : ℝ)) :=
  Measurable.ite (measurableSet_le ((measurable_pi_apply true).comp hr)
    ((measurable_pi_apply false).comp hr)) measurable_const measurable_const

private theorem measurable_insert_type (i : Bool) (s : ℝ) :
    Measurable (insert i s : OpponentProfile (fun _ : Bool ↦ ℝ) i → Bool → ℝ) :=
  (measurable_insert i).comp (measurable_const.prodMk measurable_id)

private theorem integrable_value {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (i : Bool) {θ r : X → Bool → ℝ} (hθ : Integrable (fun x ↦ θ x i) μ) (hr : Measurable r) :
    Integrable (fun x ↦ tradeEnvironment.value i (θ x) (efficientTrade (r x))) μ := by
  have h := hθ.mul_bdd (measurable_efficientTrade hr).aestronglyMeasurable
    (c := 1) (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (efficientTrade (r x)).property.1]
      exact (efficientTrade (r x)).property.2)
  cases i
  · exact h
  · exact h.neg

private theorem integrable_type (i : Bool) :
    Integrable (fun θ : Bool → ℝ ↦ θ i) env.prior := by
  have h (j : Bool) : Integrable (fun t : ℝ ↦ t) (env.traderLaw j) := by
    cases j
    · exact integrable_id_of_isSupportedOnInterval env.buyer_supported
    · exact integrable_id_of_isSupportedOnInterval env.seller_supported
  have hmap : env.prior.map (fun θ : Bool → ℝ ↦ θ i) = env.traderLaw i :=
    (measurePreserving_eval env.traderLaw i).map_eq
  have hi := h i
  rw [← hmap] at hi
  exact hi.comp_measurable (measurable_pi_apply i)

private theorem integrable_insert_type (i j : Bool) (r : ℝ) :
    Integrable (fun θo ↦ insert i r θo j) (env.prior.map (drop i)) := by
  have hm : Measurable (fun θo : OpponentProfile (fun _ : Bool ↦ ℝ) i ↦ insert i r θo j) :=
    (measurable_pi_apply j).comp (measurable_insert_type i r)
  apply (integrable_map_measure hm.aestronglyMeasurable (measurable_drop i).aemeasurable).2
  change Integrable (fun θ : Bool → ℝ ↦ insert i r (drop i θ) j) env.prior
  by_cases hji : j = i
  · subst j
    simpa only [insert_self] using
      (integrable_const r : Integrable (fun _ : Bool → ℝ ↦ r) env.prior)
  · simpa only [insert_of_ne _ _ _ hji, drop] using integrable_type j

private theorem integrableOn :
    ExpectedGrovesIntegrableOn tradeEnvironment env.prior efficientTrade env.reportSet := by
  constructor
  · intro i s _ r _
    exact integrable_value i (integrable_insert_type i i s) (measurable_insert_type i r)
  · intro i r _
    exact integrable_finsetSum _ fun j _ ↦
      integrable_value j (integrable_insert_type i j r) (measurable_insert_type i r)

private theorem integrable_welfareExcl (i : Bool) :
    Integrable (fun θ ↦ tradeEnvironment.welfareExcl i θ (efficientTrade θ)) env.prior :=
  integrable_finsetSum _ fun j _ ↦ integrable_value j (integrable_type j) measurable_id

private theorem totalValue_eq (θ : Bool → ℝ) (q : Set.Icc (0 : ℝ) 1) :
    tradeEnvironment.totalValue θ q = (θ false - θ true) * (q : ℝ) := by
  unfold QuasilinearEnvironment.totalValue
  rw [Fintype.sum_bool]
  change -(θ true * (q : ℝ)) + θ false * (q : ℝ) = _
  ring

private theorem trade_maximizes :
    IsTotalValueMaximizingOn tradeEnvironment agvMechanism Set.univ := by
  rw [isTotalValueMaximizingOn_iff]
  intro r
  refine ⟨trivial, fun q _ ↦ ?_⟩
  change tradeEnvironment.totalValue r q ≤ tradeEnvironment.totalValue r (efficientTrade r)
  simp only [totalValue_eq, efficientTrade]
  by_cases h : r true ≤ r false
  · rw [ite_eq_left h]
    exact mul_le_mul_of_nonneg_left q.property.2 (sub_nonneg.mpr h)
  · rw [ite_eq_right h]
    exact mul_le_mul_of_nonpos_left q.property.1 (sub_nonpos.mpr (le_of_not_ge h))

/-- Truthful reporting maximizes interim utility over the closed unit interval for each trader. -/
theorem isBICOn :
    IsBICOn tradeEnvironment agvMechanism env.prior env.beliefs env.reportSet :=
  isBICOn_agv _ _ _ (isIndependentOfOpponents_pi env.traderLaw)
    (QuasilinearEnvironment.isPrivateValues_ofPrivate _) _ integrableOn integrable_welfareExcl
    _ trade_maximizes

/-- Both traders' interim incentives hold in the bilateral model. -/
theorem isBayesIC : mechanism.IsBayesIC env := by
  have htrade : mechanism.TradeSlicesIntegrable env := by
    apply BilateralMechanism.TradeSlicesIntegrable.of_measurable
    · intro v _
      exact Measurable.ite (measurableSet_le measurable_id measurable_const)
        measurable_const measurable_const
    · intro c _
      exact Measurable.ite (measurableSet_le measurable_const measurable_id)
        measurable_const measurable_const
  apply (BilateralMechanism.isBayesIC_iff_isBICOn htrade).2
  rw [toDirectMechanism_eq]
  exact isBICOn

private theorem integrable_transfer (i : Bool) :
    Integrable (agvMechanism.transfer i) env.prior := by
  have h (j : Bool) : Integrable
      (fun r : Bool → ℝ ↦ expectedExternality tradeEnvironment env.prior efficientTrade j (r j))
      env.prior :=
    (integrable_expectedExternality tradeEnvironment env.prior efficientTrade
      (isIndependentOfOpponents_pi env.traderLaw) j (integrable_welfareExcl j)).comp_measurable
      (measurable_pi_apply j)
  change Integrable (balancedTransfer (expectedExternality tradeEnvironment env.prior
    efficientTrade) i) env.prior
  unfold balancedTransfer
  exact (h i).sub ((integrable_finsetSum (Finset.univ.erase i) fun j _ ↦ h j).const_mul _)

private theorem budgetBalance : mechanism.IsExAnteBudgetBalanced env ∧
    (∫ v, mechanism.buyerPay env v ∂(env.buyerLaw : Measure ℝ)) =
      ∫ c, mechanism.sellerRecv env c ∂(env.sellerLaw : Measure ℝ) := by
  apply BilateralMechanism.budgetBalance_of_isBudgetBalanced
  · rw [toDirectMechanism_eq]
    exact isBudgetBalanced_agv tradeEnvironment env.prior efficientTrade
  · rw [toDirectMechanism_eq]
    exact integrable_transfer false

/-- The bilateral AGV mechanism has integrable transfers and balances its ex-ante budget. -/
theorem isExAnteBudgetBalanced : mechanism.IsExAnteBudgetBalanced env := budgetBalance.1

/-- The lowest buyer's and highest-cost seller's interim utilities sum to `-1 / 6`. -/
theorem endpoint_utility_sum_eq_neg_one_sixth :
    mechanism.buyerUtility env 0 + mechanism.sellerUtility env 1 = -(1 / 6) := by
  have h := BilateralMechanism.budgetSurplus_eq isBayesIC isEfficient
  rw [budgetBalance.2, sub_self, overlap_integral] at h
  change 0 = -(1 / 6) - mechanism.buyerUtility env 0 - mechanism.sellerUtility env 1 at h
  linarith

/-- At least one of the two boundary types has negative interim utility. -/
theorem endpoint_utility_neg :
    mechanism.buyerUtility env 0 < 0 ∨ mechanism.sellerUtility env 1 < 0 := by
  by_contra! h
  linarith [endpoint_utility_sum_eq_neg_one_sixth, h.1, h.2]

end MathEconLibExamples.Mechanism.BilateralTradeAGV
