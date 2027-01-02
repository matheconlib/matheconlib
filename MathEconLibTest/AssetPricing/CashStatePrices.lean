/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.AssetPricing.CashStatePrices
import Mathlib.Tactic.NormNum

/-! Two-state boundary: the zero-cost first-state claim is an arbitrage even
though a nonnegative normalized state-price vector exists. -/

@[expose] public noncomputable section

namespace MathEconLibTest.CashStatePrices

open MathEconLib.AssetPricing.CashStatePrices

/-- The cost of a claim is its payoff in the second state. -/
def stateCost : (Bool → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj true

/-- All terminal payoff vectors are tradable. -/
def delivery : (Bool → ℝ) →ₗ[ℝ] (Bool → ℝ) := LinearMap.id

/-- The normalized cash claim. -/
def cash : Bool → ℝ := 1

/-- The nonnegative boundary state-price vector. -/
def boundaryPrice : Bool → ℝ := fun i => if i then 1 else 0

/-- A free claim paying one in the first state alone. -/
def freeClaim : Bool → ℝ := fun i => if i then 0 else 1

theorem cash_cost : stateCost cash = 1 := rfl

theorem cash_delivery : delivery cash = 1 := rfl

theorem boundary_certificate :
    0 ≤ boundaryPrice ∧ (∑ i, boundaryPrice i) = 1 ∧
      boundaryPrice false = 0 ∧ ∀ x, stateCost x = boundaryPrice ⬝ᵥ delivery x := by
  refine ⟨?_, ?_, rfl, ?_⟩
  · intro i
    cases i <;> norm_num [boundaryPrice]
  · simp [boundaryPrice]
  · intro x
    simp [stateCost, boundaryPrice, delivery, dotProduct]

theorem no_uniform_gain :
    ∀ x, stateCost x ≤ 0 → ¬ ∀ i, 0 < delivery x i := by
  obtain ⟨h, hsum, _, hprice⟩ := boundary_certificate
  exact (nonneg_prices_iff_no_uniform_gain stateCost delivery cash cash_cost cash_delivery).mp
    ⟨boundaryPrice, h, hsum, hprice⟩

theorem free_claim_arbitrage :
    stateCost freeClaim = 0 ∧ 0 ≤ delivery freeClaim ∧ delivery freeClaim ≠ 0 := by
  refine ⟨rfl, ?_, ?_⟩
  · intro i
    cases i <;> norm_num [delivery, freeClaim]
  · intro h
    have hh := congrFun h false
    norm_num [delivery, freeClaim] at hh

/-- No strictly positive state-price representation can coexist with the free claim. -/
theorem no_positive_certificate :
    ¬ ∃ q : Bool → ℝ, (∀ i, 0 < q i) ∧ (∑ i, q i) = 1 ∧
      ∀ x, stateCost x = q ⬝ᵥ delivery x := by
  intro h
  have hn :=
    (pos_prices_iff_no_arbitrage stateCost delivery cash cash_cost cash_delivery).mp h
  obtain ⟨hc, hd, hne⟩ := free_claim_arbitrage
  exact hne (hn freeClaim hc.le hd).2

end MathEconLibTest.CashStatePrices
