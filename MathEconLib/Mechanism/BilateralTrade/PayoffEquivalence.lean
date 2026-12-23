/-
Copyright (c) 2026 Bradford Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bradford Cowgill
-/
module

public import MathEconLib.Mechanism.BilateralTrade.MyersonSatterthwaite
import MathEconLib.Mechanism.PayoffEquivalence

/-!
# Payoff equivalence for efficient bilateral trade

The expected gains conditional on a trader's type determine the increments of
that trader's truthful interim utility. The allocation may choose any trade
probability when the reported value equals the reported cost.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace MathEconLib.BilateralTrade

/-- Expected efficient gains from trade conditional on the buyer's value. -/
def Environment.buyerWelfare (E : Environment) (v : ℝ) : ℝ :=
  ∫ c, max (v - c) 0 ∂(E.sellerLaw : Measure ℝ)

/-- Expected efficient gains from trade conditional on the seller's cost. -/
def Environment.sellerWelfare (E : Environment) (c : ℝ) : ℝ :=
  ∫ v, max (v - c) 0 ∂(E.buyerLaw : Measure ℝ)

namespace BilateralMechanism

variable (E : Environment) (M : BilateralMechanism)

/-- The allocation realizes all available gains from trade at every declared report profile.
Either decision at equal value and cost attains the same gains. -/
def IsGainsMaximizing : Prop :=
  ∀ v ∈ Icc E.valueLow E.valueHigh, ∀ c ∈ Icc E.costLow E.costHigh,
    (v - c) * M.trade v c = max (v - c) 0

/-- The trade-at-ties rule maximizes gains from trade. -/
theorem IsEfficient.isGainsMaximizing (h : M.IsEfficient E) : M.IsGainsMaximizing E := by
  intro v hv c hc
  rw [h v hv c hc]
  by_cases hcv : c ≤ v
  · simp [hcv]
  · simp [hcv, max_eq_right (sub_nonpos.mpr (le_of_not_ge hcv))]

variable {E M}

private theorem weighted_gain_le (a : ℝ) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    a * q ≤ max a 0 := by
  by_cases ha : 0 ≤ a
  · exact (mul_le_of_le_one_right ha hq.2).trans (le_max_left _ _)
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ha) hq.1).trans (le_max_right _ _)

private theorem integrable_buyerWelfare (E : Environment) (v : ℝ) :
    Integrable (fun c ↦ max (v - c) 0) (E.sellerLaw : Measure ℝ) :=
  ((integrable_const v).sub (integrable_id_of_isSupportedOnInterval E.seller_supported)).sup
    (integrable_const 0)

private theorem integrable_sellerWelfare (E : Environment) (c : ℝ) :
    Integrable (fun v ↦ max (v - c) 0) (E.buyerLaw : Measure ℝ) :=
  ((integrable_id_of_isSupportedOnInterval E.buyer_supported).sub (integrable_const c)).sup
    (integrable_const 0)

private theorem sub_eq_of_common_scalar_slope {l u : ℝ} {f g a : ℝ → ℝ}
    (hf : ∀ s ∈ Icc l u, ∀ t ∈ Icc l u, f s + (t - s) * a s ≤ f t)
    (hg : ∀ s ∈ Icc l u, ∀ t ∈ Icc l u, g s + (t - s) * a s ≤ g t)
    {s t : ℝ} (hs : s ∈ Icc l u) (ht : t ∈ Icc l u) :
    f t - f s = g t - g s := by
  refine Mechanism.sub_eq_sub_of_common_linear_supports
    (l := fun x ↦ a x • LinearMap.id) (convex_Icc l u) ?_ ?_ hs ht
  · intro x hx y hy
    simpa [mul_comm] using hf x hx y hy
  · intro x hx y hy
    simpa [mul_comm] using hg x hx y hy

private theorem buyerWelfare_support (hi : M.IsInterimIntegrable E)
    (heff : M.IsGainsMaximizing E) {s t : ℝ}
    (hs : s ∈ Icc E.valueLow E.valueHigh) :
    E.buyerWelfare s + (t - s) * M.buyerTrade E s ≤ E.buyerWelfare t := by
  have hq := (hi.buyer s hs).1.const_mul (t - s)
  calc
    _ = ∫ c, (max (s - c) 0 + (t - s) * M.trade s c) ∂(E.sellerLaw : Measure ℝ) := by
      rw [integral_add (integrable_buyerWelfare E s) hq, integral_const_mul]
      rfl
    _ ≤ _ := by
      apply integral_mono_ae ((integrable_buyerWelfare E s).add hq)
        (integrable_buyerWelfare E t)
      filter_upwards [E.seller_supported] with c hc
      change max (s - c) 0 + (t - s) * M.trade s c ≤ max (t - c) 0
      rw [← heff s hs c hc, ← add_mul]
      convert weighted_gain_le (t - c) (M.trade_mem s c) using 1
      ring

private theorem sellerWelfare_support (hi : M.IsInterimIntegrable E)
    (heff : M.IsGainsMaximizing E) {s t : ℝ}
    (hs : s ∈ Icc E.costLow E.costHigh) :
    E.sellerWelfare s + (s - t) * M.sellerTrade E s ≤ E.sellerWelfare t := by
  have hq := (hi.seller s hs).1.const_mul (s - t)
  calc
    _ = ∫ v, (max (v - s) 0 + (s - t) * M.trade v s) ∂(E.buyerLaw : Measure ℝ) := by
      rw [integral_add (integrable_sellerWelfare E s) hq, integral_const_mul]
      rfl
    _ ≤ _ := by
      apply integral_mono_ae ((integrable_sellerWelfare E s).add hq)
        (integrable_sellerWelfare E t)
      filter_upwards [E.buyer_supported] with v hv
      change max (v - s) 0 + (s - t) * M.trade v s ≤ max (v - t) 0
      rw [← heff v hv s hs, ← add_mul]
      convert weighted_gain_le (v - t) (M.trade_mem v s) using 1
      ring

/-- Under Bayesian IC and gains maximization, the buyer's interim utility and conditional gains
from trade have the same increments over the declared value interval. -/
theorem buyerUtility_sub_eq_buyerWelfare_sub (hbic : M.IsBayesIC E)
    (heff : M.IsGainsMaximizing E) {s t : ℝ}
    (hs : s ∈ Icc E.valueLow E.valueHigh) (ht : t ∈ Icc E.valueLow E.valueHigh) :
    M.buyerUtility E t - M.buyerUtility E s = E.buyerWelfare t - E.buyerWelfare s := by
  refine sub_eq_of_common_scalar_slope (a := M.buyerTrade E) ?_ ?_ hs ht
  · intro x hx y hy
    have h := ((M.isBayesIC_iff E).mp hbic).2.1 y hy x hx
    unfold buyerUtility
    nlinarith only [h]
  · exact fun _ hx _ _ ↦ buyerWelfare_support hbic.1 heff hx

/-- Under Bayesian IC and gains maximization, the seller's interim utility and conditional gains
from trade have the same increments over the declared cost interval. -/
theorem sellerUtility_sub_eq_sellerWelfare_sub (hbic : M.IsBayesIC E)
    (heff : M.IsGainsMaximizing E) {s t : ℝ}
    (hs : s ∈ Icc E.costLow E.costHigh) (ht : t ∈ Icc E.costLow E.costHigh) :
    M.sellerUtility E t - M.sellerUtility E s = E.sellerWelfare t - E.sellerWelfare s := by
  refine sub_eq_of_common_scalar_slope (a := fun c ↦ -M.sellerTrade E c) ?_ ?_ hs ht
  · intro x hx y hy
    have h := ((M.isBayesIC_iff E).mp hbic).2.2 y hy x hx
    unfold sellerUtility
    nlinarith only [h]
  · intro x hx y _
    nlinarith only [sellerWelfare_support hbic.1 heff (t := y) hx]

end BilateralMechanism
end MathEconLib.BilateralTrade
