/-
Copyright (c) 2026 Bradford Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bradford Cowgill
-/
module

public import MathEconLib.AssetMarket.Pricing
public import Mathlib.Data.Fintype.Option

import MathEconLib.ForMathlib.Analysis.Convex.PositiveExtension

/-!
# Pricing an additional security

Adjoining a security adds a payoff column and a date-zero quote to the market.
In finitely many states, the quotes that preserve no arbitrage are the values
assigned by strictly positive state prices of the original market. Replication
fixes the quote on marketed claims. For unmarketed claims the admissible quote
lies strictly between the costs of all lower and upper hedges. Hedge costs
determine both bounds on quotes. Attainment is a separate question.
-/

@[expose] public section

namespace MathEconLib.AssetMarket.Market

variable {A Ω : Type*} (M : Market A Ω)

/-- Add a security with payoff `y` and quote `r` at index `none`. -/
def adjoinClaim (y : Ω → ℝ) (r : ℝ) : Market (Option A) Ω where
  price a := a.elim r M.price
  payoff := Matrix.of fun ω a ↦ a.elim (y ω) (M.payoff ω)

variable [Fintype A]

section StatePrices

variable [Fintype Ω]

/-- A state-price vector prices the enlarged market if it prices the old assets
and values the added claim at its quote. -/
theorem isStatePrice_adjoinClaim_iff (q : Ω → ℝ) (y : Ω → ℝ) (r : ℝ) :
    (M.adjoinClaim y r).IsStatePrice q ↔ M.IsStatePrice q ∧ q ⬝ᵥ y = r := by
  simp only [isStatePrice_iff_forall_asset]
  constructor
  · intro h
    exact ⟨fun a ↦ h (some a), (h none).symm⟩
  · rintro ⟨h, hy⟩ a
    cases a with
    | none => exact hy.symm
    | some a => exact h a

/-- An added security preserves no arbitrage exactly when a strictly positive
state-price vector prices the original market and supports the quote. -/
theorem noArbitrage_adjoinClaim_iff (y : Ω → ℝ) (r : ℝ) :
    (M.adjoinClaim y r).NoArbitrage ↔
      ∃ q : Ω → ℝ, (∀ ω, 0 < q ω) ∧ M.IsStatePrice q ∧ q ⬝ᵥ y = r := by
  simp only [noArbitrage_iff_exists_pos_isStatePrice, isStatePrice_adjoinClaim_iff]

end StatePrices

variable [Finite Ω]

/-- A marketed claim has exactly one admissible quote, its replication cost. -/
theorem noArbitrage_adjoinClaim_iff_of_delivery_eq (h : M.NoArbitrage)
    {θ : A → ℝ} {y : Ω → ℝ} (hy : M.delivery θ = y) (r : ℝ) :
    (M.adjoinClaim y r).NoArbitrage ↔ r = M.cost θ := by
  let := Fintype.ofFinite Ω
  rw [M.noArbitrage_adjoinClaim_iff]
  constructor
  · rintro ⟨q, _, hq, hr⟩
    calc
      r = q ⬝ᵥ y := hr.symm
      _ = M.cost θ := by rw [hq θ, hy]
  · intro hr
    obtain ⟨q, hq, hp⟩ := M.noArbitrage_iff_exists_pos_isStatePrice.mp h
    refine ⟨q, hq, hp, ?_⟩
    rw [← hy, ← hp θ, hr]

/-- The quote for an unmarketed claim must strictly exceed every lower hedge
cost and be strictly below every upper hedge cost. -/
theorem noArbitrage_adjoinClaim_iff_of_notMem_marketed (h : M.NoArbitrage)
    {y : Ω → ℝ} (hy : y ∉ M.marketed) (r : ℝ) :
    (M.adjoinClaim y r).NoArbitrage ↔
      (∀ θ, M.delivery θ ≤ y → M.cost θ < r) ∧
        (∀ θ, y ≤ M.delivery θ → r < M.cost θ) := by
  let := Fintype.ofFinite Ω
  exact (M.noArbitrage_adjoinClaim_iff y r).trans
    (M.cost.exists_pos_dotProduct_eq_iff_of_notMem_range M.delivery
      (M.noArbitrage_iff_exists_pos_isStatePrice.mp h) hy r)

/-- The least upper bound on admissible quotes equals the greatest lower bound
on superhedge costs, whenever either bound exists as a real number. -/
theorem isLUB_noArbitrage_adjoinClaim_iff_isGLB
    (h : M.NoArbitrage) (y : Ω → ℝ) (b : ℝ) :
    IsLUB {r | (M.adjoinClaim y r).NoArbitrage} b ↔
      IsGLB {r | ∃ θ, y ≤ M.delivery θ ∧ M.cost θ = r} b := by
  let := Fintype.ofFinite Ω
  simpa only [noArbitrage_adjoinClaim_iff, IsStatePrice] using
    M.cost.isLUB_pos_dotProduct_iff_isGLB M.delivery
      (M.noArbitrage_iff_exists_pos_isStatePrice.mp h) y b

/-- The greatest lower bound on admissible quotes equals the least upper bound
on subhedge costs, whenever either bound exists as a real number. -/
theorem isGLB_noArbitrage_adjoinClaim_iff_isLUB
    (h : M.NoArbitrage) (y : Ω → ℝ) (b : ℝ) :
    IsGLB {r | (M.adjoinClaim y r).NoArbitrage} b ↔
      IsLUB {r | ∃ θ, M.delivery θ ≤ y ∧ M.cost θ = r} b := by
  let := Fintype.ofFinite Ω
  simpa only [noArbitrage_adjoinClaim_iff, IsStatePrice] using
    M.cost.isGLB_pos_dotProduct_iff_isLUB M.delivery
      (M.noArbitrage_iff_exists_pos_isStatePrice.mp h) y b

end MathEconLib.AssetMarket.Market
