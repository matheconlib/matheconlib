/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.QuantalPricing.Supply
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Exact two-market recovery of scalar cost and logit noise

With binary price actions, each market supplies one quantity/log-odds equation.
A nonzero determinant gives explicit common cost and noise formulas. Conditional
quantities and revenues integrate the observed independent opponents. Positive
normalized own probabilities and positive candidate noise make the formulas
equivalent to an actual conditional logit fit, without assuming a fit exists.
Costs are unrestricted. A recovered nonpositive noise is inadmissible in this
positive-noise model. These are exact specification results, not statistical
inference or evidence that observed market data satisfy the model.
-/

@[expose] public section
noncomputable section
namespace MathEconLib.Examples.Econometrics.QuantalPricing

/-- Cramer's formulas are equivalent to the two scalar specification equations. -/
theorem scalar_two_row_iff {q₁ q₂ l₁ l₂ y₁ y₂ c τ : ℝ}
    (hdet : q₁ * l₂ - q₂ * l₁ ≠ 0) :
    (q₁ * c + τ * l₁ = y₁ ∧ q₂ * c + τ * l₂ = y₂) ↔
      c = (y₁ * l₂ - y₂ * l₁) / (q₁ * l₂ - q₂ * l₁) ∧
      τ = (q₁ * y₂ - q₂ * y₁) / (q₁ * l₂ - q₂ * l₁) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor
    · apply (eq_div_iff hdet).mpr
      linear_combination l₂ * h₁ - l₁ * h₂
    · apply (eq_div_iff hdet).mpr
      linear_combination q₁ * h₂ - q₂ * h₁
  · rintro ⟨hc, ht⟩
    have hc' := (eq_div_iff hdet).mp hc
    have ht' := (eq_div_iff hdet).mp ht
    constructor
    · apply mul_right_cancel₀ hdet
      linear_combination q₁ * hc' + l₁ * ht'
    · apply mul_right_cancel₀ hdet
      linear_combination q₂ * hc' + l₂ * ht'

/-- Two binary-price markets recover a firm's common scalar cost and positive
noise from its conditional quantities, revenues, and observed log odds. -/
theorem conditional_scalar_recovery {I : Type*} [Fintype I] [DecidableEq I]
    (Q : Bool → I → (I → Bool) → Unit → ℝ) (R : Bool → I → (I → Bool) → ℝ)
    (p : Bool → I → Bool → ℝ) (i : I) {c τ : ℝ} (hτ : 0 < τ)
    (hp : ∀ m a, 0 < p m i a) (hp₁ : ∀ m, ∑ a, p m i a = 1) :
    let q := fun m ↦ conditionalQuantity Q p i m true () -
      conditionalQuantity Q p i m false ()
    let l := fun m ↦ logOdds (p m i) false true
    let y := fun m ↦ conditionalRevenue R p i m true - conditionalRevenue R p i m false
    let D := q false * l true - q true * l false
    D ≠ 0 → ((∀ m, p m i = response τ
      (profit (conditionalQuantity Q p i m) (conditionalRevenue R p i m) (fun _ ↦ c))) ↔
      c = (y false * l true - y true * l false) / D ∧
      τ = (q false * y true - q true * y false) / D) := by
  dsimp only
  intro hdet
  rw [← scalar_two_row_iff hdet]
  have hm (m : Bool) : (p m i = response τ
      (profit (conditionalQuantity Q p i m) (conditionalRevenue R p i m) (fun _ ↦ c))) ↔
      (conditionalQuantity Q p i m true () - conditionalQuantity Q p i m false ()) * c +
        τ * logOdds (p m i) false true =
        conditionalRevenue R p i m true - conditionalRevenue R p i m false := by
    rw [response_profit_iff hτ _ _ _ _ false (hp m) (hp₁ m)]
    simp [Bool.forall_bool, logOdds]
  constructor
  · intro h
    exact ⟨(hm false).mp (h false), (hm true).mp (h true)⟩
  · rintro ⟨h₀, h₁⟩ m
    apply (hm m).mpr
    cases m
    · exact h₀
    · exact h₁

end MathEconLib.Examples.Econometrics.QuantalPricing
