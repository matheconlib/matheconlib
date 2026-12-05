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

/-- Under efficiency, the buyer's interim trade probability is the cost CDF. -/
example (heff : M.IsEfficient E) {v : ℝ} (hv : v ∈ Icc E.valueLow E.valueHigh) :
    M.buyerTrade E v = cdf (E.sellerLaw : Measure ℝ) v :=
  M.buyerTrade_eq_cdf E heff hv

end MathEconLibTest.Mechanism.MyersonSatterthwaitePublicImport
