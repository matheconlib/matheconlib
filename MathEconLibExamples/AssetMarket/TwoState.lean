/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathEconLib.AssetMarket.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Replication with a bond and one state claim

The bond costs `3/4` and pays one unit in each state. A second asset costs `1/4` and pays
one unit only in the first state. A target `(x,y)` can be met with `y` bonds and `x-y`
units of the second asset for a total cost of `x/4 + y/2`. If the second asset is
withdrawn, the attainable payoffs are precisely the constant claims.
-/

@[expose] public section

open MathEconLib.AssetMarket

namespace MathEconLib.Examples.TwoState

/-- The first column is the bond and the second is the single-state claim. -/
noncomputable def market : Market (Fin 2) (Fin 2) where
  price := ![3 / 4, 1 / 4]
  payoff := !![1, 1; 1, 0]

/-- Match the second state with bonds and make up the difference in the first. -/
noncomputable def hedge (x y : ℝ) : Fin 2 → ℝ := ![y, x - y]

theorem delivery_hedge (x y : ℝ) : market.delivery (hedge x y) = ![x, y] := by
  funext i
  fin_cases i <;>
    simp [Market.delivery_apply, market, hedge, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem cost_hedge (x y : ℝ) : market.cost (hedge x y) = x / 4 + y / 2 := by
  simp [Market.cost_apply, market, hedge, dotProduct, Fin.sum_univ_two]
  ring

/-- Apply the public completeness criterion to the hedge of an arbitrary claim. -/
theorem complete : market.IsComplete := by
  apply market.isComplete_iff_surjective.mpr
  intro f
  refine ⟨hedge (f 0) (f 1), ?_⟩
  rw [delivery_hedge]
  funext i
  fin_cases i <;> rfl

/-- The same bond trading on its own. -/
noncomputable def bondOnly : Market Unit (Fin 2) where
  price _ := 3 / 4
  payoff := Matrix.of fun _ _ ↦ 1

theorem bondOnly_delivery (θ : Unit → ℝ) (i : Fin 2) : bondOnly.delivery θ i = θ () := by
  simp [Market.delivery_apply, bondOnly, Matrix.mulVec, dotProduct]

/-- Exactly the constant claims remain attainable. -/
theorem bondOnly_mem_marketed_iff (f : Fin 2 → ℝ) :
    f ∈ bondOnly.marketed ↔ f 0 = f 1 := by
  rw [bondOnly.mem_marketed_iff]
  constructor
  · rintro ⟨θ, rfl⟩
    rw [bondOnly_delivery, bondOnly_delivery]
  · intro h
    refine ⟨fun _ ↦ f 0, ?_⟩
    funext i
    rw [bondOnly_delivery]
    fin_cases i
    · rfl
    · exact h

/-- Removing the state claim makes its own payoff unattainable. -/
theorem unit_claim_notMem : ![(1 : ℝ), 0] ∉ bondOnly.marketed := by
  simp [bondOnly_mem_marketed_iff]

theorem incomplete : ¬bondOnly.IsComplete := by
  intro h
  exact unit_claim_notMem ((bondOnly.mem_marketed_iff _).mpr
    (bondOnly.isComplete_iff_surjective.mp h _))

end MathEconLib.Examples.TwoState
