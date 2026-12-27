/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Mechanism.BilateralTrade.Basic
public import MathEconLib.Mechanism.Core.BayesianIC
public import MathEconLib.Mechanism.Core.SolutionConcepts

/-!
# Bilateral trade in the quasilinear Bayesian API

A trade probability is an outcome in `Set.Icc (0 : ℝ) 1`. The buyer is indexed by `false` and
values the outcome at value times probability. The seller is indexed by `true` and values it at
minus cost times probability. Each trader's opponent belief is constant at the other trader's law.
The declared intervals specify both the true types and the reports tested for Bayesian IC.

## Main statements

* `BilateralMechanism.buyer_interimUtility_eq` and
  `BilateralMechanism.seller_interimUtility_eq` identify the two interim payoffs at each declared
  report and arbitrary true type, under interim integrability.
* `BilateralMechanism.isBayesIC_iff_isBICOn` equates the pointwise Bayesian incentive
  compatibility predicates when trade slices are integrable.
* `BilateralMechanism.budgetBalance_of_isBudgetBalanced` derives ex-ante balance and equality of
  expected interim transfers from exact balance and joint integrability of the buyer's transfer.

## Tags

bilateral trade, Bayesian incentive compatibility, independent types, budget balance
-/

@[expose] public noncomputable section

open MeasureTheory Set
open MathEconLib.GameTheory.BayesianPrior
open MathEconLib.Mechanism.DirectMechanism.Quasilinear

namespace MathEconLib.BilateralTrade

/-- At trade probability `q`, a buyer with value `v` values the outcome at `v * q`, and a seller
with cost `c` values it at `-(c * q)`. -/
def tradeEnvironment : Mechanism.QuasilinearEnvironment Bool (fun _ ↦ ℝ) (Icc (0 : ℝ) 1) :=
  Mechanism.QuasilinearEnvironment.ofPrivate fun i s q ↦ if i then -(s * q.val) else s * q.val

namespace Environment

/-- The type law of the buyer (`false`) or seller (`true`). -/
def traderLaw (E : Environment) (i : Bool) : Measure ℝ :=
  if i then E.sellerLaw else E.buyerLaw

instance (E : Environment) (i : Bool) : IsProbabilityMeasure (E.traderLaw i) := by
  cases i
  · change IsProbabilityMeasure (E.buyerLaw : Measure ℝ)
    infer_instance
  · change IsProbabilityMeasure (E.sellerLaw : Measure ℝ)
    infer_instance

/-- Independent buyer values and seller costs. -/
abbrev prior (E : Environment) : Measure (Bool → ℝ) := Measure.pi E.traderLaw

/-- Each trader's belief about the opponent is the opponent's marginal law at every own type. -/
def beliefs (E : Environment) : ConditionalBeliefs E.prior :=
  independentBeliefs (isIndependentOfOpponents_pi E.traderLaw)

/-- The declared closed value and cost intervals, used for true types and reports. -/
def reportSet (E : Environment) (i : Bool) : Set ℝ :=
  if i then Icc E.costLow E.costHigh else Icc E.valueLow E.valueHigh

end Environment

private def opponentIndex (i : Bool) : {j : Bool // j ≠ i} :=
  ⟨!i, by cases i <;> decide⟩

private def opponentEquiv (i : Bool) : OpponentProfile (fun _ : Bool ↦ ℝ) i ≃ᵐ ℝ where
  toFun θo := θo (opponentIndex i)
  invFun x := fun _ ↦ x
  left_inv θo := by
    funext j
    exact congrArg θo (Subtype.ext (Bool.eq_not_of_ne j.property).symm)
  right_inv _ := rfl
  measurable_toFun := measurable_pi_apply _
  measurable_invFun := measurable_pi_iff.2 fun _ ↦ measurable_id

private theorem measurePreserving_opponentEquiv (E : Environment) (i : Bool) (s : ℝ) :
    MeasurePreserving (opponentEquiv i) (E.beliefs.opponents i s) (E.traderLaw (!i)) := by
  refine ⟨(opponentEquiv i).measurable, ?_⟩
  change (E.prior.map (drop i)).map (opponentEquiv i) = E.traderLaw (!i)
  exact (Measure.map_map (μ := E.prior) (opponentEquiv i).measurable
      (measurable_drop (Θ := fun _ : Bool ↦ ℝ) i)).trans
    (measurePreserving_eval E.traderLaw (!i)).map_eq

private def profileEquiv : (Bool → ℝ) ≃ᵐ ℝ × ℝ where
  toEquiv := Equiv.boolArrowEquivProd ℝ
  measurable_toFun := (measurable_pi_apply false).prodMk (measurable_pi_apply true)
  measurable_invFun := measurable_pi_iff.2 fun i ↦ by
    cases i
    · exact measurable_fst
    · exact measurable_snd

private theorem measurePreserving_profileEquiv (E : Environment) :
    MeasurePreserving profileEquiv E.prior
      ((E.buyerLaw : Measure ℝ).prod (E.sellerLaw : Measure ℝ)) := by
  refine ⟨profileEquiv.measurable, (Measure.prod_eq fun s t hs ht ↦ ?_).symm⟩
  have hpre : profileEquiv ⁻¹' (s ×ˢ t) = univ.pi (fun i : Bool ↦ if i then t else s) := by
    ext θ
    change (θ false, θ true) ∈ s ×ˢ t ↔ _
    simp only [mem_prod, mem_pi, mem_univ, true_implies, Bool.forall_bool]
    rfl
  rw [Measure.map_apply profileEquiv.measurable (hs.prod ht), hpre,
    Measure.pi_pi, Fintype.prod_bool]
  exact mul_comm _ _

namespace BilateralMechanism

variable {E : Environment} {M : BilateralMechanism}

/-- At each report pair, the direct mechanism trades with the bilateral mechanism's prescribed
probability. The buyer's signed transfer is the negative of the payment charged to her, and the
seller's signed transfer is the receipt. -/
def toDirectMechanism (M : BilateralMechanism) :
    Mechanism.DirectMechanism Bool (fun _ ↦ ℝ) (Icc (0 : ℝ) 1) where
  outcome θ := ⟨M.trade (θ false) (θ true), M.trade_mem (θ false) (θ true)⟩
  transfer i θ :=
    if i then M.sellerReceipt (θ false) (θ true) else -M.buyerPayment (θ false) (θ true)

/-- Each declared report yields an integrable trade-probability slice under the opponent law. -/
structure TradeSlicesIntegrable (M : BilateralMechanism) (E : Environment) : Prop where
  /-- Integrable trade probability at every declared buyer report. -/
  buyer : ∀ v ∈ Icc E.valueLow E.valueHigh,
    Integrable (fun c ↦ M.trade v c) (E.sellerLaw : Measure ℝ)
  /-- Integrable trade probability at every declared seller report. -/
  seller : ∀ c ∈ Icc E.costLow E.costHigh,
    Integrable (fun v ↦ M.trade v c) (E.buyerLaw : Measure ℝ)

private theorem integrable_tradeSlice {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf : Measurable f) (hmem : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hmem x).1]
    exact (hmem x).2)

/-- Measurable trade slices are integrable because the probabilities lie in `[0, 1]`. -/
theorem TradeSlicesIntegrable.of_measurable
    (hbuyer : ∀ v ∈ Icc E.valueLow E.valueHigh, Measurable (fun c ↦ M.trade v c))
    (hseller : ∀ c ∈ Icc E.costLow E.costHigh, Measurable (fun v ↦ M.trade v c)) :
    M.TradeSlicesIntegrable E where
  buyer v hv := integrable_tradeSlice (hbuyer v hv) (M.trade_mem v)
  seller c hc := integrable_tradeSlice (hseller c hc) (fun v ↦ M.trade_mem v c)

private theorem buyerUtility_slice (M : BilateralMechanism) (v r : ℝ)
    (θo : OpponentProfile (fun _ : Bool ↦ ℝ) false) :
    tradeEnvironment.utility M.toDirectMechanism false (insert false v θo)
        (Function.update (insert false v θo) false r) =
      v * M.trade r (opponentEquiv false θo) - M.buyerPayment r (opponentEquiv false θo) := by
  have h : true ≠ false := by decide
  simp only [Mechanism.QuasilinearEnvironment.utility, tradeEnvironment,
    Mechanism.QuasilinearEnvironment.value_ofPrivate, toDirectMechanism,
    Function.update_self, Function.update_of_ne h, insert_self, insert_of_ne false v θo h]
  exact (sub_eq_add_neg _ _).symm

private theorem sellerUtility_slice (M : BilateralMechanism) (c r : ℝ)
    (θo : OpponentProfile (fun _ : Bool ↦ ℝ) true) :
    tradeEnvironment.utility M.toDirectMechanism true (insert true c θo)
        (Function.update (insert true c θo) true r) =
      M.sellerReceipt (opponentEquiv true θo) r - c * M.trade (opponentEquiv true θo) r := by
  have h : false ≠ true := by decide
  simp only [Mechanism.QuasilinearEnvironment.utility, tradeEnvironment,
    Mechanism.QuasilinearEnvironment.value_ofPrivate, toDirectMechanism,
    Function.update_self, Function.update_of_ne h, insert_self, insert_of_ne true c θo h]
  exact (add_comm _ _).trans (sub_eq_add_neg _ _).symm

private theorem buyer_slice_integrable_iff (M : BilateralMechanism) (E : Environment) (v r : ℝ) :
    Integrable (fun θo ↦ tradeEnvironment.utility M.toDirectMechanism false (insert false v θo)
      (Function.update (insert false v θo) false r)) (E.beliefs.opponents false v) ↔
      Integrable (fun c ↦ v * M.trade r c - M.buyerPayment r c) (E.sellerLaw : Measure ℝ) := by
  simp only [buyerUtility_slice]
  exact (measurePreserving_opponentEquiv E false v).integrable_comp_emb
    (opponentEquiv false).measurableEmbedding
    (g := fun c ↦ v * M.trade r c - M.buyerPayment r c)

private theorem seller_slice_integrable_iff (M : BilateralMechanism) (E : Environment) (c r : ℝ) :
    Integrable (fun θo ↦ tradeEnvironment.utility M.toDirectMechanism true (insert true c θo)
      (Function.update (insert true c θo) true r)) (E.beliefs.opponents true c) ↔
      Integrable (fun v ↦ M.sellerReceipt v r - c * M.trade v r) (E.buyerLaw : Measure ℝ) := by
  simp only [sellerUtility_slice]
  exact (measurePreserving_opponentEquiv E true c).integrable_comp_emb
    (opponentEquiv true).measurableEmbedding
    (g := fun v ↦ M.sellerReceipt v r - c * M.trade v r)

/-- At a declared buyer report `r`, shared interim utility is value times expected trade
probability minus the expected payment. -/
theorem buyer_interimUtility_eq (h : M.IsInterimIntegrable E) {r : ℝ}
    (hr : r ∈ Icc E.valueLow E.valueHigh) (v : ℝ) :
    interimUtility tradeEnvironment M.toDirectMechanism E.prior E.beliefs false v r =
      v * M.buyerTrade E r - M.buyerPay E r := by
  rw [interimUtility_eq_integral, ← M.buyerProblem_payoff E v r,
    buyerProblem_payoff_eq_integral h hr v]
  simp only [buyerUtility_slice]
  exact (measurePreserving_opponentEquiv E false v).integral_comp'
    (fun c ↦ v * M.trade r c - M.buyerPayment r c)

/-- At a declared seller report `r`, shared interim utility is the expected receipt minus
cost times expected trade probability. -/
theorem seller_interimUtility_eq (h : M.IsInterimIntegrable E) {r : ℝ}
    (hr : r ∈ Icc E.costLow E.costHigh) (c : ℝ) :
    interimUtility tradeEnvironment M.toDirectMechanism E.prior E.beliefs true c r =
      M.sellerRecv E r - c * M.sellerTrade E r := by
  rw [interimUtility_eq_integral, ← M.sellerProblem_payoff E c r,
    sellerProblem_payoff_eq_integral h hr c]
  simp only [sellerUtility_slice]
  exact (measurePreserving_opponentEquiv E true c).integral_comp'
    (fun v ↦ M.sellerReceipt v r - c * M.trade v r)

/-- With integrable trade slices, the bilateral mechanism is Bayesian IC exactly when its shared
direct mechanism is pointwise Bayesian IC on the declared intervals. -/
theorem isBayesIC_iff_isBICOn (htrade : M.TradeSlicesIntegrable E) :
    M.IsBayesIC E ↔ IsBICOn tradeEnvironment M.toDirectMechanism E.prior E.beliefs E.reportSet := by
  rw [M.isBayesIC_iff E]
  constructor
  · rintro ⟨hint, hbuyer, hseller⟩
    constructor
    · intro i s _ r hr
      cases i
      · obtain ⟨ht, hp⟩ := hint.buyer r hr
        exact (buyer_slice_integrable_iff M E s r).2 ((ht.const_mul s).sub hp)
      · obtain ⟨ht, hp⟩ := hint.seller r hr
        exact (seller_slice_integrable_iff M E s r).2 (hp.sub (ht.const_mul s))
    · intro i s hs r hr
      cases i
      · rw [buyer_interimUtility_eq hint hr, buyer_interimUtility_eq hint hs]
        exact hbuyer s hs r hr
      · rw [seller_interimUtility_eq hint hr, seller_interimUtility_eq hint hs]
        exact hseller s hs r hr
  · intro h
    have hint : M.IsInterimIntegrable E := by
      constructor
      · intro r hr
        have ht := htrade.buyer r hr
        have hu := (buyer_slice_integrable_iff M E r r).1 (h.integrable false r hr r hr)
        refine ⟨ht, ?_⟩
        exact ((ht.const_mul r).sub hu).congr (ae_of_all _ fun _ ↦ sub_sub_cancel _ _)
      · intro r hr
        have ht := htrade.seller r hr
        have hu := (seller_slice_integrable_iff M E r r).1 (h.integrable true r hr r hr)
        refine ⟨ht, ?_⟩
        exact (hu.add (ht.const_mul r)).congr (ae_of_all _ fun _ ↦ sub_add_cancel _ _)
    refine ⟨hint, ?_, ?_⟩
    · intro v hv r hr
      simpa only [buyer_interimUtility_eq hint hr, buyer_interimUtility_eq hint hv] using
        h.bic false v hv r hr
    · intro c hc r hr
      simpa only [seller_interimUtility_eq hint hr, seller_interimUtility_eq hint hc] using
        h.bic true c hc r hr

/-- Exact balance of the shared transfers makes the buyer payment equal the seller receipt at
every report pair. With the buyer's shared transfer jointly integrable, the bilateral mechanism
is ex-ante budget balanced and its two expected interim transfers agree. -/
theorem budgetBalance_of_isBudgetBalanced (hbal : M.toDirectMechanism.IsBudgetBalanced)
    (hpay : Integrable (M.toDirectMechanism.transfer false) E.prior) :
    M.IsExAnteBudgetBalanced E ∧
      (∫ v, M.buyerPay E v ∂(E.buyerLaw : Measure ℝ)) =
        ∫ c, M.sellerRecv E c ∂(E.sellerLaw : Measure ℝ) := by
  have hsame (v c : ℝ) : M.buyerPayment v c = M.sellerReceipt v c := by
    have h := hbal (profileEquiv.symm (v, c))
    simp only [Fintype.sum_bool] at h
    change M.sellerReceipt v c + -M.buyerPayment v c = 0 at h
    exact (sub_eq_zero.mp (show M.sellerReceipt v c - M.buyerPayment v c = 0 from h)).symm
  change Integrable (-(fun θ : Bool → ℝ ↦ M.buyerPayment (θ false) (θ true))) E.prior at hpay
  have hb : Integrable (fun x : ℝ × ℝ ↦ M.buyerPayment x.1 x.2)
      ((E.buyerLaw : Measure ℝ).prod (E.sellerLaw : Measure ℝ)) :=
    (measurePreserving_profileEquiv E).integrable_comp_emb
      profileEquiv.measurableEmbedding |>.mp (integrable_neg_iff.mp hpay)
  have hs : Integrable (fun x : ℝ × ℝ ↦ M.sellerReceipt x.1 x.2)
      ((E.buyerLaw : Measure ℝ).prod (E.sellerLaw : Measure ℝ)) := by
    simpa only [hsame] using hb
  constructor
  · refine ⟨hb, hs, ?_⟩
    simp only [hsame, sub_self, integral_zero, le_refl]
  · simp only [buyerPay, sellerRecv]
    rw [← integral_prod _ hb, ← integral_prod_symm _ hs]
    simp only [hsame]

end BilateralMechanism
end MathEconLib.BilateralTrade
