/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

import MathEconLib

/-! Full-signature pins through the library umbrella, including arbitrary firm families. -/

set_option linter.privateModule false

-- These named checks are private to the test module.
set_option linter.privateModule false

namespace MathEconLibTest.Firm.PriceSupportAPI

open MathEconLib MathEconLib.Firm MathEconLib.Competition

section Aggregation

open scoped Pointwise

variable {I E : Type*} [Fintype I] [AddCommGroup E] [Module ℝ E]
    {q : E →ₗ[ℝ] ℝ} {Y : I → Set E}

theorem feasible_decomposition {y : I → E} (hy : ∀ i, y i ∈ Y i) :
    (∑ i, y i) ∈ profitMaximizers q (∑ i, Y i) ↔ ∀ i, y i ∈ profitMaximizers q (Y i) :=
  sum_mem_profitMaximizers_iff hy

theorem industry_supply :
    profitMaximizers q (∑ i, Y i) = ∑ i, profitMaximizers q (Y i) :=
  profitMaximizers_sum q Y

theorem industry_profit {v : I → ℝ} (h : ∀ i, AttainsProfit q (Y i) (v i)) :
    AttainsProfit q (∑ i, Y i) (∑ i, v i) :=
  AttainsProfit.sum h

end Aggregation

section Firm

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  {q q₁ q₂ : E →ₗ[ℝ] ℝ} {Y : Set E} {y y₁ y₂ : E} {v : ℝ}

theorem feasibility_and_optimality :
    y ∈ profitMaximizers q Y ↔ y ∈ Y ∧ IsMaxOn q Y y :=
  mem_profitMaximizers_iff

theorem image_optimality {A : Type*} {S : Set A} (f : A → E)
    {a : A} (ha : a ∈ S) :
    f a ∈ profitMaximizers q (f '' S) ↔ IsMaxOn (fun x ↦ q (f x)) S a :=
  mem_profitMaximizers_image_iff f ha

theorem attained_profit_definition :
    AttainsProfit q Y v ↔ ∃ y ∈ profitMaximizers q Y, q y = v := Iff.rfl

theorem attained_profit_bound (h : AttainsProfit q Y v) (hy : y ∈ Y) : q y ≤ v := h.le hy

theorem attained_profit_level (h : AttainsProfit q Y v) :
    y ∈ profitMaximizers q Y ↔ y ∈ Y ∧ q y = v := h.mem_profitMaximizers_iff

theorem price_bounds (h₁ : y₁ ∈ profitMaximizers q₁ Y)
    (h₂ : y₂ ∈ profitMaximizers q₂ Y) :
    (q₂ - q₁) y₁ ≤ q₂ y₂ - q₁ y₁ ∧ q₂ y₂ - q₁ y₁ ≤ (q₂ - q₁) y₂ :=
  price_change_bounds h₁ h₂

theorem supply_law (h₁ : y₁ ∈ profitMaximizers q₁ Y)
    (h₂ : y₂ ∈ profitMaximizers q₂ Y) : 0 ≤ (q₂ - q₁) (y₂ - y₁) :=
  law_of_supply h₁ h₂

end Firm

theorem deviation_membership {I E : Type*} [Sub E] (Y : I → Set E) (y : I → E) (d : E) :
    d ∈ feasibleDeviations Y y ↔ ∃ i, ∃ z ∈ Y i, z - y i = d := Iff.rfl

section Separation

variable {I E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

theorem normalized_separation (Δ : Set E) (u : E) :
    (∃ q : E →L[ℝ] ℝ, q u = 1 ∧ ∀ d ∈ Δ, q d ≤ 0) ↔
      u ∉ (PointedCone.hull ℝ Δ).closure :=
  MathEconLib.exists_normalized_support_iff_notMem_closedCone Δ u

theorem majorant_separation (R : Set (E × ℝ)) :
    (∃ p : E →L[ℝ] ℝ, ∀ q ∈ R, q.2 ≤ p q.1) ↔
      ((0, 1) : E × ℝ) ∉ (PointedCone.hull ℝ R).closure :=
  MathEconLib.exists_continuousLinearMap_majorant_iff_unit_notMem_closedCone R

-- Deliberately no finiteness or separation axiom on the commodity space.
theorem normalized_common_price (Y : I → Set E) (y : I → E)
    (hy : ∀ i, y i ∈ Y i) (u : E) :
    (∃ q : E →L[ℝ] ℝ, q u = 1 ∧ ∀ i, y i ∈ profitMaximizers q.toLinearMap (Y i)) ↔
      u ∉ (PointedCone.hull ℝ (feasibleDeviations Y y)).closure :=
  exists_common_price_iff_numeraire_notMem_closedCone Y y hy u

theorem nonzero_common_price (Y : I → Set E) (y : I → E) (hy : ∀ i, y i ∈ Y i) :
    (∃ q : E →L[ℝ] ℝ, q ≠ 0 ∧ ∀ i, y i ∈ profitMaximizers q.toLinearMap (Y i)) ↔
      (PointedCone.hull ℝ (feasibleDeviations Y y)).closure ≠ ⊤ :=
  exists_nonzero_common_price_iff_closedCone_ne_top Y y hy

end Separation

section Competition

open SupportingPrice

variable {I : Type*} {A : I → Type*} {E : Type*} [AddCommGroup E] [Module ℝ E]
  (P : Problem I A E)

theorem firm_bridge (p : E →ₗ[ℝ] ℝ) (a : (i : I) → A i) :
    P.IsPriceResponse p a ↔ ∀ i, a i ∈ P.feasible i ∧ P.netOutput i (a i) ∈
      profitMaximizers (netOutputPrice p) (P.netOutput i '' P.feasible i) :=
  P.isPriceResponse_iff_profitMaximizers p a

theorem charge_contribution {p₁ p₂ : E →ₗ[ℝ] ℝ} {a₁ a₂ : (i : I) → A i}
    (h₁ : P.IsPriceResponse p₁ a₁) (h₂ : P.IsPriceResponse p₂ a₂) (i : I) :
    (p₂ - p₁) (P.contribution i (a₂ i) - P.contribution i (a₁ i)) ≤ 0 :=
  P.charge_change_contribution_nonpos h₁ h₂ i

variable [Fintype I]

theorem aggregate_response (p : E →ₗ[ℝ] ℝ) (a : (i : I) → A i) :
    P.IsPriceResponse p a ↔ a ∈ P.feasibleProfiles ∧ ∀ b ∈ P.feasibleProfiles,
      P.totalBenefit b - P.totalBenefit a ≤ p (P.aggregate b - P.aggregate a) :=
  P.isPriceResponse_iff_aggregate p a

theorem response_and_support {a : (i : I) → A i} (ha : a ∈ P.feasibleProfiles)
    (S : Set E) (p : E →ₗ[ℝ] ℝ) :
    (P.IsPriceResponse p a ∧ SupportsOn S P.damage p (P.aggregate a)) ↔
      ∀ q ∈ P.priceComparisons a S, q.2 ≤ p q.1 :=
  P.priceResponse_and_support_iff ha S p

theorem supporting_welfare {p : E →ₗ[ℝ] ℝ} {a : (i : I) → A i} {S : Set E}
    (h : P.IsPriceResponse p a)
    (hS : ∀ a' ∈ P.feasibleProfiles, P.aggregate a' ∈ S)
    (hs : SupportsOn S P.damage p (P.aggregate a)) : a ∈ P.welfareMaximizers :=
  Problem.mem_welfareMaximizers_of_isPriceResponse h hS hs

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
  [LocallyConvexSpace ℝ E]

theorem price_alternative {a : (i : I) → A i} (ha : a ∈ P.feasibleProfiles) (S : Set E) :
    (∃ p : E →L[ℝ] ℝ, P.IsPriceResponse p.toLinearMap a ∧
      SupportsOn S P.damage p.toLinearMap (P.aggregate a)) ↔
    ((0, 1) : E × ℝ) ∉ (PointedCone.hull ℝ (P.priceComparisons a S)).closure :=
  P.exists_price_iff_no_pure_money_gain ha S

theorem coverage_welfare {a : (i : I) → A i} {S : Set E}
    (ha : a ∈ P.feasibleProfiles)
    (hS : ∀ a' ∈ P.feasibleProfiles, P.aggregate a' ∈ S)
    (hcone : ((0, 1) : E × ℝ) ∉ (PointedCone.hull ℝ (P.priceComparisons a S)).closure) :
    a ∈ P.welfareMaximizers :=
  P.mem_welfareMaximizers_of_no_pure_money_gain ha hS hcone

end Competition

/-- The scalar Pigou response is the same profit-maximizing firm contract. -/
theorem pigou_bridge {I : Type*} (P : Pigou.Problem I) (τ : ℝ) (e : I → ℝ) :
    P.IsTaxResponse τ e ↔ ∀ i, e i ∈ P.toProblem.feasible i ∧
      P.toProblem.netOutput i (e i) ∈
        profitMaximizers (SupportingPrice.netOutputPrice (Pigou.charge τ))
          (P.toProblem.netOutput i '' P.toProblem.feasible i) :=
  P.toProblem.isPriceResponse_iff_profitMaximizers (Pigou.charge τ) e

theorem pigou_welfare {I : Type*} [Fintype I] {P : Pigou.Problem I}
    {τ : ℝ} {e : I → ℝ} (h : P.IsTaxResponse τ e)
    (hs : P.SupportsDamageAt τ (∑ i, e i)) : e ∈ P.welfareMaximizers :=
  Pigou.Problem.mem_welfareMaximizers_of_isTaxResponse h hs

end MathEconLibTest.Firm.PriceSupportAPI
