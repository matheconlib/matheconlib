/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Competition.SupportingPrice
public import MathEconLib.ForMathlib.NormalizedConeSeparation
import Mathlib.Tactic.Linarith

/-!
# An exact alternative for a common supporting price

The first family of deviations measures the firm's benefit and contribution changes. The
second reverses the change in aggregate and damage. In both cases, consistency requires the
money coordinate to be bounded above by the same price of the aggregate coordinate.
-/

@[expose] public section

namespace MathEconLib.Competition.SupportingPrice.Problem

open Set

variable {I : Type*} [Fintype I] {A : I → Type*} {E : Type*}
  [AddCommGroup E] [Module ℝ E] (P : Problem I A E)

/-- Signed comparisons required of a common price. The damage comparisons range only over
the requested support domain. Cone combinations combine inequalities evaluated at the
candidate; they need not themselves be feasible changes of production. -/
def priceComparisons (a : (i : I) → A i) (S : Set E) : Set (E × ℝ) :=
  {q | (∃ i, ∃ x ∈ P.feasible i, q = (P.contribution i x - P.contribution i (a i),
      P.benefit i x - P.benefit i (a i))) ∨
    ∃ z ∈ S, q = (P.aggregate a - z, P.damage (P.aggregate a) - P.damage z)}

/-- A specified price works precisely when it prices every comparison consistently. -/
theorem priceResponse_and_support_iff {a : (i : I) → A i} (ha : a ∈ P.feasibleProfiles)
    (S : Set E) (p : E →ₗ[ℝ] ℝ) :
    (P.IsPriceResponse p a ∧ SupportsOn S P.damage p (P.aggregate a)) ↔
      ∀ q ∈ P.priceComparisons a S, q.2 ≤ p q.1 := by
  constructor
  · rintro ⟨hfirm, hdam⟩ q (⟨i, x, hx, rfl⟩ | ⟨z, hz, rfl⟩)
    · have h := hfirm.isMaxOn i hx
      change P.benefit i x - p (P.contribution i x) ≤
        P.benefit i (a i) - p (P.contribution i (a i)) at h
      simp only [map_sub]
      linarith
    · have h := hdam z hz
      simp only [map_sub] at h
      simp only [map_sub]
      linarith
  · intro h
    constructor
    · apply isPriceResponse_iff.mpr
      intro i
      refine ⟨ha i, fun x hx => ?_⟩
      have hi := h _ (Or.inl ⟨i, x, hx, rfl⟩)
      simp only [map_sub] at hi
      change P.benefit i x - p (P.contribution i x) ≤
        P.benefit i (a i) - p (P.contribution i (a i))
      linarith
    · intro z hz
      have hd := h _ (Or.inr ⟨z, hz, rfl⟩)
      simp only [map_sub] at hd
      rw [map_sub]
      linarith

/-- A common continuous price exists exactly when closed conic aggregation of all price
comparisons cannot yield a unit of money at zero net contribution. Firm menus and damage
on the chosen support domain may be nonconvex or discontinuous. This certifies a response
and support on `S`. The welfare corollary also needs coverage of all feasible aggregates. -/
theorem exists_price_iff_no_pure_money_gain [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {a : (i : I) → A i} (ha : a ∈ P.feasibleProfiles) (S : Set E) :
    (∃ p : E →L[ℝ] ℝ, P.IsPriceResponse p.toLinearMap a ∧
      SupportsOn S P.damage p.toLinearMap (P.aggregate a)) ↔
    ((0, 1) : E × ℝ) ∉ (PointedCone.hull ℝ (P.priceComparisons a S)).closure := by
  simpa only [P.priceResponse_and_support_iff ha, ContinuousLinearMap.coe_coe] using
    (exists_continuousLinearMap_majorant_iff_unit_notMem_closedCone (P.priceComparisons a S))

/-- When the support domain covers every feasible comparison, the cone test certifies
welfare optimality. For a smaller domain, omitted damage comparisons can reverse the ranking. -/
theorem mem_welfareMaximizers_of_no_pure_money_gain [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {a : (i : I) → A i} {S : Set E} (ha : a ∈ P.feasibleProfiles)
    (hS : ∀ a' ∈ P.feasibleProfiles, P.aggregate a' ∈ S)
    (hcone : ((0, 1) : E × ℝ) ∉ (PointedCone.hull ℝ (P.priceComparisons a S)).closure) :
    a ∈ P.welfareMaximizers := by
  obtain ⟨_, hresp, hsupp⟩ := (P.exists_price_iff_no_pure_money_gain ha S).2 hcone
  exact mem_welfareMaximizers_of_isPriceResponse hresp hS hsupp

end MathEconLib.Competition.SupportingPrice.Problem
