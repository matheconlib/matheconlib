/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

public import MathEconLib

/-!
# Public-import pins for bilateral trade

These checks import only `MathEconLib` and pin the statements of the Myerson–Satterthwaite
development.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open MathEconLib MathEconLib.BilateralTrade

namespace MathEconLibTest.Mechanism.MyersonSatterthwaitePublicImport

variable {E : Environment} {M : BilateralMechanism}

example (hbic : M.IsBayesIC E) (heff : M.IsEfficient E) :
    (∫ v, M.buyerPay E v ∂(E.buyerLaw : Measure ℝ)) -
        ∫ c, M.sellerRecv E c ∂(E.sellerLaw : Measure ℝ) =
      -(∫ t in max E.valueLow E.costLow..min E.valueHigh E.costHigh,
          cdf (E.sellerLaw : Measure ℝ) t * E.buyerLaw.probAtLeast t) -
        M.buyerUtility E E.valueLow - M.sellerUtility E E.costHigh :=
  BilateralMechanism.budgetSurplus_eq hbic heff

example (hv : E.valueLow < E.valueHigh) (hc : E.costLow < E.costHigh)
    (hlo : E.costLow < E.valueHigh) (hhi : E.valueLow < E.costHigh)
    (hcost : ∀ t, E.costLow < t → 0 < cdf (E.sellerLaw : Measure ℝ) t)
    (hvalue : ∀ t, t < E.valueHigh → 0 < E.buyerLaw.probAtLeast t) :
    ¬ (M.IsBayesIC E ∧ M.IsInterimIR E ∧ M.IsEfficient E ∧ M.IsExAnteBudgetBalanced E) :=
  BilateralMechanism.myerson_satterthwaite hv hc hlo hhi hcost hvalue

/-- The guard covers the buyer's trade and payment slices at every declared report. -/
example (h : M.IsInterimIntegrable E) {v : ℝ} (hv : v ∈ Icc E.valueLow E.valueHigh) :
    Integrable (fun c ↦ M.trade v c) (E.sellerLaw : Measure ℝ) ∧
      Integrable (fun c ↦ M.buyerPayment v c) (E.sellerLaw : Measure ℝ) :=
  h.buyer v hv

/-- The guard covers the seller's trade and receipt slices at every declared report. -/
example (h : M.IsInterimIntegrable E) {c : ℝ} (hc : c ∈ Icc E.costLow E.costHigh) :
    Integrable (fun v ↦ M.trade v c) (E.buyerLaw : Measure ℝ) ∧
      Integrable (fun v ↦ M.sellerReceipt v c) (E.buyerLaw : Measure ℝ) :=
  h.seller c hc

/-- Guarded buyer payoff bridge. -/
example (h : M.IsInterimIntegrable E) {v' : ℝ} (hv' : v' ∈ Icc E.valueLow E.valueHigh) (v : ℝ) :
    (M.buyerProblem E).payoff v v' =
      ∫ c, (v * M.trade v' c - M.buyerPayment v' c) ∂(E.sellerLaw : Measure ℝ) :=
  BilateralMechanism.buyerProblem_payoff_eq_integral h hv' v

/-- Guarded seller payoff bridge. -/
example (h : M.IsInterimIntegrable E) {c' : ℝ} (hc' : c' ∈ Icc E.costLow E.costHigh) (c : ℝ) :
    (M.sellerProblem E).payoff (-c) (-c') =
      ∫ v, (M.sellerReceipt v c' - c * M.trade v c') ∂(E.buyerLaw : Measure ℝ) :=
  BilateralMechanism.sellerProblem_payoff_eq_integral h hc' c

/-- Bayesian incentive compatibility carries the guard. -/
example : M.IsBayesIC E ↔
    M.IsInterimIntegrable E ∧
      (∀ v ∈ Icc E.valueLow E.valueHigh, ∀ v' ∈ Icc E.valueLow E.valueHigh,
        v * M.buyerTrade E v' - M.buyerPay E v' ≤ v * M.buyerTrade E v - M.buyerPay E v) ∧
      (∀ c ∈ Icc E.costLow E.costHigh, ∀ c' ∈ Icc E.costLow E.costHigh,
        M.sellerRecv E c' - c * M.sellerTrade E c' ≤ M.sellerRecv E c - c * M.sellerTrade E c) :=
  M.isBayesIC_iff E

/-- Interim individual rationality carries the guard. -/
example : M.IsInterimIR E ↔
    M.IsInterimIntegrable E ∧
      (∀ v ∈ Icc E.valueLow E.valueHigh, 0 ≤ M.buyerUtility E v) ∧
      (∀ c ∈ Icc E.costLow E.costHigh, 0 ≤ M.sellerUtility E c) :=
  M.isInterimIR_iff E

/-- Under efficiency, the buyer's interim trade probability is the cost CDF. -/
example (heff : M.IsEfficient E) {v : ℝ} (hv : v ∈ Icc E.valueLow E.valueHigh) :
    M.buyerTrade E v = cdf (E.sellerLaw : Measure ℝ) v :=
  M.buyerTrade_eq_cdf E heff hv

end MathEconLibTest.Mechanism.MyersonSatterthwaitePublicImport
