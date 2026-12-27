/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Mechanism

/-!
# Public-import pins for the bilateral trade adapter

The mechanism umbrella provides the guarded payoff, Bayesian IC, and budget balance bridges
between the bilateral and shared quasilinear mechanisms.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open MathEconLib.BilateralTrade
open MathEconLib.Mechanism.DirectMechanism.Quasilinear

namespace MathEconLibTest.Mechanism.BilateralTradeCompatibilityPublicImport

variable {E : Environment} {M : BilateralMechanism}

example (hbuyer : ∀ v ∈ Icc E.valueLow E.valueHigh, Measurable (fun c ↦ M.trade v c))
    (hseller : ∀ c ∈ Icc E.costLow E.costHigh, Measurable (fun v ↦ M.trade v c)) :
    M.TradeSlicesIntegrable E :=
  BilateralMechanism.TradeSlicesIntegrable.of_measurable hbuyer hseller

example (h : M.IsInterimIntegrable E) {r : ℝ} (hr : r ∈ Icc E.valueLow E.valueHigh) (v : ℝ) :
    interimUtility tradeEnvironment M.toDirectMechanism E.prior E.beliefs false v r =
      v * M.buyerTrade E r - M.buyerPay E r :=
  BilateralMechanism.buyer_interimUtility_eq h hr v

example (h : M.IsInterimIntegrable E) {r : ℝ} (hr : r ∈ Icc E.costLow E.costHigh) (c : ℝ) :
    interimUtility tradeEnvironment M.toDirectMechanism E.prior E.beliefs true c r =
      M.sellerRecv E r - c * M.sellerTrade E r :=
  BilateralMechanism.seller_interimUtility_eq h hr c

example (htrade : M.TradeSlicesIntegrable E) :
    M.IsBayesIC E ↔ IsBICOn tradeEnvironment M.toDirectMechanism E.prior E.beliefs E.reportSet :=
  BilateralMechanism.isBayesIC_iff_isBICOn htrade

example (hbal : M.toDirectMechanism.IsBudgetBalanced)
    (hpay : Integrable (M.toDirectMechanism.transfer false) E.prior) :
    M.IsExAnteBudgetBalanced E ∧
      (∫ v, M.buyerPay E v ∂(E.buyerLaw : Measure ℝ)) =
        ∫ c, M.sellerRecv E c ∂(E.sellerLaw : Measure ℝ) :=
  BilateralMechanism.budgetBalance_of_isBudgetBalanced hbal hpay

end MathEconLibTest.Mechanism.BilateralTradeCompatibilityPublicImport
