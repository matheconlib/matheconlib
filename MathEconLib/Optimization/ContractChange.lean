/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.MixedPrice
import Mathlib.Tactic.Linarith

/-!
# Paying for a change in capacity and contracted deliveries

An operator can keep today's plan for free or pay a fixed fee for a different
contract. Even if neither price vector is unique, the new prices give a lower
bound and the old prices an upper bound on willingness to pay.
-/

@[expose] public section

namespace MathEconLib.Optimization.ContractChange

open MathEconLib.Optimization.FiniteLP

variable {I R J : Type*} [Fintype I] [Fintype R] [Fintype J]
variable {A : Matrix R I ℝ} {S : Matrix J I ℝ}
variable {b b' p p' : R → ℝ} {d d' q q' : J → ℝ} {c x y : I → ℝ}

/-- Prices at the two endpoints bracket the realized gain. -/
theorem gain_bounds (hx : Balanced A b S d x) (hy : Balanced A b' S d' y)
    (hp : PassesProbes A S c x b p d q) (hp' : PassesProbes A S c y b' p' d' q') :
    (dotProduct b' p' + dotProduct d' q') - (dotProduct b p' + dotProduct d q') ≤
        dotProduct c y - dotProduct c x ∧
    dotProduct c y - dotProduct c x ≤
        (dotProduct b' p + dotProduct d' q) - (dotProduct b p + dotProduct d q) := by
  refine ⟨?_, (globalQuote_iff_probes hx).mpr hp _ _ _ hy⟩
  have h := (globalQuote_iff_probes hy).mpr hp' _ _ _ hx
  linarith only [h]

/-- If the old prices also pass at a candidate new plan, the change in the
old bill is exactly the largest fee any feasible new plan can cover. -/
theorem fee_iff (hx : Balanced A b S d x) (hy : Balanced A b' S d' y)
    (hp : PassesProbes A S c x b p d q) (hp' : PassesProbes A S c y b' p d' q)
    (fee : ℝ) :
    (∃ z, Balanced A b' S d' z ∧ fee + dotProduct c x ≤ dotProduct c z) ↔
      fee ≤ (dotProduct b' p + dotProduct d' q) - (dotProduct b p + dotProduct d q) := by
  constructor
  · rintro ⟨z, hz, h⟩
    exact (le_sub_iff_add_le.mpr h).trans ((globalQuote_iff_probes hx).mpr hp _ _ _ hz)
  · intro h
    exact ⟨y, hy, le_sub_iff_add_le.mp (h.trans ((exact_gain_iff_probes hp hy).mpr hp').ge)⟩

end MathEconLib.Optimization.ContractChange
