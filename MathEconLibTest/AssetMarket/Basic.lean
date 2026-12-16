/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module


import MathEconLibExamples.AssetMarket.TwoState

/-!
# Tests for one-period asset markets

Exercise the portfolio maps with arbitrary state types, compare the bundled and unbundled
interfaces, and check the two-state spanning and non-spanning results.
-/

open MathEconLib AssetMarket

namespace MathEconLibTest.AssetMarket

universe u v

variable {A : Type u} {Ω : Type v} [Fintype A] (M : Market A Ω) (θ η : A → ℝ)

example : M.cost θ = M.price ⬝ᵥ θ := M.cost_apply θ

example : M.delivery θ = M.payoff.mulVec θ := M.delivery_apply θ

example (p : A → ℝ) : cost p θ = p ⬝ᵥ θ := cost_apply p θ

example (D : Matrix Ω A ℝ) : delivery D θ = D.mulVec θ := delivery_apply D θ

example : M.cost = cost M.price := rfl

example : M.delivery = delivery M.payoff := rfl

example : M.cost (θ + η) = M.cost θ + M.cost η := map_add M.cost θ η

example (r : ℝ) : M.delivery (r • θ) = r • M.delivery θ := map_smul M.delivery r θ

example [DecidableEq A] (a : A) : M.cost (Pi.single a 1) = M.price a := by simp

example [DecidableEq A] (a : A) : M.delivery (Pi.single a 1) = M.payoff.col a := by simp

example : M.delivery θ ∈ M.marketed := (M.mem_marketed_iff _).2 ⟨θ, rfl⟩

example (h : M.IsComplete) (y : Ω → ℝ) : ∃ θ, M.delivery θ = y :=
  M.isComplete_iff_surjective.mp h y

open MathEconLib.Examples.TwoState

example : market.IsComplete := complete

example (x y : ℝ) : market.cost (hedge x y) = x / 4 + y / 2 := cost_hedge x y

example : ![(1 : ℝ), 0] ∉ bondOnly.marketed := unit_claim_notMem

example : ¬bondOnly.IsComplete := incomplete

end MathEconLibTest.AssetMarket
