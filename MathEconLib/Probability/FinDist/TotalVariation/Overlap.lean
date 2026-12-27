/-
Copyright (c) 2026 Robert Kirkby, Sven Benson, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby, Sven Benson, Bo Cowgill
-/
module

public import MathEconLib.Probability.FinDist.TotalVariation

/-!
# Finite total variation and overlap

Two finite distributions share at each outcome the smaller of their two masses.
Total variation is the part of unit mass outside this overlap.

## Provenance

The identity uses the row-overlap calculation in
[Sven Benson's finite mixture stability draft](https://github.com/matheconlib/matheconlib/pull/480),
which adapts Robert Kirkby's
[`SargentStachurski.MarkovDynamics.l1_vecMul_le`](https://github.com/LeanEconomics/DynamicProgramming/blob/0d9ef27d23dede6661b9ffeb71d653cf37a426cc/FiniteStates/MarkovDynamics/MarkovDynamics/PositiveChains.lean#L67-L94).
-/

@[expose] public section

open scoped BigOperators

namespace MathEconLib.Probability.FinDist

variable {α : Type*} [Fintype α]

/-- Total variation is one minus the sum of the pointwise common masses. -/
theorem tv_eq_one_sub_overlap (p q : FinDist α) :
    p.tv q = 1 - ∑ x, min (p.pmf x) (q.pmf x) := by
  unfold tv
  have h : (∑ x, |p.pmf x - q.pmf x|) = 2 * (1 - ∑ x, min (p.pmf x) (q.pmf x)) := by
    calc
      _ = ∑ x, (p.pmf x + q.pmf x - 2 * min (p.pmf x) (q.pmf x)) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [abs_sub_comm, ← max_sub_min_eq_abs]
        linarith only [min_add_max (p.pmf x) (q.pmf x)]
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, p.sum_one, q.sum_one]
        ring
  linarith only [h]

end MathEconLib.Probability.FinDist
