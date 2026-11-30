/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.Competition.SupportingPrice
public import MathEconLib.Firm
public import Mathlib.LinearAlgebra.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Competitive firms and aggregate profit maximization -/

@[expose] public noncomputable section

namespace MathEconLib.Competition

open MathEconLib.Choice
open Firm (profitMaximizers lawOfSupply)

/-- Price of the money output and the externality at a charge on contributions. -/
def SupportingPrice.netOutputPrice {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : E →ₗ[ℝ] ℝ) : ℝ × E →ₗ[ℝ] ℝ :=
  LinearMap.fst ℝ ℝ E - p.comp (LinearMap.snd ℝ ℝ E)

namespace SupportingPrice.Problem

variable {I : Type*} {A : I → Type*} {E : Type*} [AddCommGroup E] [Module ℝ E]
variable (P : SupportingPrice.Problem I A E)

/-- Money output and aggregate contribution associated with an action. -/
def netOutput (i : I) (x : A i) : ℝ × E := (P.benefit i x, P.contribution i x)

/-- Feasible actions implement profit-maximizing net outputs exactly at a price response. -/
theorem isPriceResponse_iff_profitMaximizers (p : E →ₗ[ℝ] ℝ) (a : (i : I) → A i) :
    P.IsPriceResponse p a ↔ ∀ i, a i ∈ P.feasible i ∧ P.netOutput i (a i) ∈
      profitMaximizers (SupportingPrice.netOutputPrice p)
        (P.netOutput i '' P.feasible i) := by
  constructor
  · intro h i
    exact ⟨h.mem_feasible i, (Firm.mem_profitMaximizers_image_iff _ (h.mem_feasible i)).2
      (h.isMaxOn i)⟩
  · intro h
    apply isPriceResponse_iff.2
    intro i
    exact ⟨(h i).1, (Firm.mem_profitMaximizers_image_iff _ (h i).1).1 (h i).2⟩

/-- At two charges, the change in the charge values the induced change in a firm's contribution
weakly negatively. At two scalar taxes, a higher tax induces weakly lower emissions. -/
theorem chargeChange_contribution_nonpos {p₁ p₂ : E →ₗ[ℝ] ℝ} {a₁ a₂ : (i : I) → A i}
    (h₁ : P.IsPriceResponse p₁ a₁) (h₂ : P.IsPriceResponse p₂ a₂) (i : I) :
    (p₂ - p₁) (P.contribution i (a₂ i) - P.contribution i (a₁ i)) ≤ 0 := by
  have h := lawOfSupply (((P.isPriceResponse_iff_profitMaximizers p₁ a₁).1 h₁ i).2)
    (((P.isPriceResponse_iff_profitMaximizers p₂ a₂).1 h₂ i).2)
  change 0 ≤ (_ - p₂ _) - (_ - p₁ _) at h
  change 0 ≤ (_ - p₂ (P.contribution i (a₂ i) - P.contribution i (a₁ i))) -
    (_ - p₁ (P.contribution i (a₂ i) - P.contribution i (a₁ i))) at h
  simp only [LinearMap.sub_apply]
  linarith

variable [Fintype I]

/-- Sum of private benefits across firms. -/
def totalBenefit (a : (i : I) → A i) : ℝ := ∑ i, P.benefit i (a i)

/-- Independent feasible actions allow aggregate profit comparisons to characterize
individual price-taking behavior. -/
theorem isPriceResponse_iff_aggregate (p : E →ₗ[ℝ] ℝ) (a : (i : I) → A i) :
    P.IsPriceResponse p a ↔ a ∈ P.feasibleProfiles ∧ ∀ b ∈ P.feasibleProfiles,
      P.totalBenefit b - P.totalBenefit a ≤ p (P.aggregate b - P.aggregate a) := by
  classical
  let f (i : I) (x : A i) := P.benefit i x - p (P.contribution i x)
  have compare (b : (i : I) → A i) :
      P.totalBenefit b - P.totalBenefit a ≤ p (P.aggregate b - P.aggregate a) ↔
      (∑ i, f i (b i)) ≤ ∑ i, f i (a i) := by
    simp only [totalBenefit, aggregate, map_sub, map_sum, f, Finset.sum_sub_distrib]
    constructor <;> intro h <;> linarith
  constructor
  · intro h
    exact ⟨h.mem_feasible, fun b hb ↦ (compare b).2 (Finset.sum_le_sum fun i _ ↦
      h.isMaxOn i (hb i))⟩
  · rintro ⟨ha, h⟩
    apply isPriceResponse_iff.2
    intro i
    refine ⟨ha i, fun x hx ↦ ?_⟩
    let b := Function.update a i x
    have hb : b ∈ P.feasibleProfiles := by
      intro j
      by_cases e : j = i
      · subst j
        simpa [b] using hx
      · simpa [b, Function.update_of_ne e] using ha j
    have hs := (compare b).1 (h b hb)
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
        ← Finset.sum_erase_add _ (fun j ↦ f j (a j)) (Finset.mem_univ i)] at hs
    have eqs : (∑ j ∈ Finset.univ.erase i, f j (b j)) =
        ∑ j ∈ Finset.univ.erase i, f j (a j) :=
      Finset.sum_congr rfl fun j hj ↦ by simp [b, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [eqs] at hs
    simpa [b, f] using (le_of_add_le_add_left hs)

end SupportingPrice.Problem
end MathEconLib.Competition
