/-
Copyright (c) 2026 Bradford Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bradford Cowgill
-/
module

import MathEconLib

/-! # Public import checks for additional-security pricing -/

open MathEconLib.AssetMarket

namespace MathEconLibTest.AssetMarket.ClaimPricing

variable {A Ω : Type*} (M : Market A Ω)

example (y : Ω → ℝ) (r : ℝ) : Market (Option A) Ω :=
  M.adjoinClaim y r

variable [Fintype A]

section StatePrices

variable [Fintype Ω]

example (q : Ω → ℝ) (y : Ω → ℝ) (r : ℝ) :
    (M.adjoinClaim y r).IsStatePrice q ↔ M.IsStatePrice q ∧ q ⬝ᵥ y = r :=
  M.isStatePrice_adjoinClaim_iff q y r

example (y : Ω → ℝ) (r : ℝ) :
    (M.adjoinClaim y r).NoArbitrage ↔
      ∃ q : Ω → ℝ, (∀ ω, 0 < q ω) ∧ M.IsStatePrice q ∧ q ⬝ᵥ y = r :=
  M.noArbitrage_adjoinClaim_iff y r

end StatePrices

variable [Finite Ω]

example (h : M.NoArbitrage) (θ : A → ℝ) (y : Ω → ℝ) (hy : M.delivery θ = y) (r : ℝ) :
    (M.adjoinClaim y r).NoArbitrage ↔ r = M.cost θ :=
  M.noArbitrage_adjoinClaim_iff_of_delivery_eq h hy r

example (h : M.NoArbitrage) (y : Ω → ℝ) (hy : y ∉ M.marketed) (r : ℝ) :
    (M.adjoinClaim y r).NoArbitrage ↔
      (∀ θ, M.delivery θ ≤ y → M.cost θ < r) ∧
        (∀ θ, y ≤ M.delivery θ → r < M.cost θ) :=
  M.noArbitrage_adjoinClaim_iff_of_notMem_marketed h hy r

example (h : M.NoArbitrage) (y : Ω → ℝ) (b : ℝ) :
    IsLUB {r | (M.adjoinClaim y r).NoArbitrage} b ↔
      IsGLB {r | ∃ θ, y ≤ M.delivery θ ∧ M.cost θ = r} b :=
  M.isLUB_noArbitrage_adjoinClaim_iff_isGLB h y b

example (h : M.NoArbitrage) (y : Ω → ℝ) (b : ℝ) :
    IsGLB {r | (M.adjoinClaim y r).NoArbitrage} b ↔
      IsLUB {r | ∃ θ, M.delivery θ ≤ y ∧ M.cost θ = r} b :=
  M.isGLB_noArbitrage_adjoinClaim_iff_isLUB h y b

end MathEconLibTest.AssetMarket.ClaimPricing
