/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

import MathEconLib

/-!
# Public API tests for one-period asset markets

Check the portfolio maps, the marketed subspace and completeness through the library
umbrella. These signatures allow arbitrary state types.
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

example (y : Ω → ℝ) : y ∈ M.marketed ↔ ∃ θ, M.delivery θ = y :=
  M.mem_marketed_iff y

example : M.IsComplete ↔ Function.Surjective M.delivery :=
  M.isComplete_iff_surjective

end MathEconLibTest.AssetMarket
