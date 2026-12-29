/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
-/
module

import MathEconLib.FairDivision.Indivisible.MaximinShare
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-!
# Certifying maximin shares with five agents and eighteen items

Two agents use the row values and three use the column values. Each type has its own
equal-value partition. These partitions certify individual shares, not simultaneous
attainment. A different, common allocation witnesses the stated fraction in each instance.

For chores we use negative weights: a utility of at least `(74/73) * (-511)` means a cost
of at most 518. Only attainment is checked here, not the impossibility of better ratios.

## References

* Yuanhongde Wang, *Doubled Logarithmic and Improved Five-Agent Inapproximability Bounds
  for Maximin Share Allocations*, Theorem 2, [DOI](https://doi.org/10.5281/zenodo.24934456).
-/

-- The data and calculations are local to these two examples.
set_option linter.privateModule false

open MathEconLib.FairDivision

namespace MathEconLib.Examples.FiveAgentMMS

private abbrev Agent := Fin 5
private abbrev Item := Fin 18
private abbrev Assignment := Alloc (Finset.univ : Finset Item) Agent

private def itemClass : Item → Fin 8 :=
  ![0, 0, 0, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 6, 6, 6, 7]

private def values (row col : Fin 8 → ℕ) (i : Agent) (e : Item) : ℕ :=
  (if i.val < 2 then row else col) (itemClass e)

private def gains := values ![24, 64, 42, 92, 2, 18, 18, 64] ![23, 65, 40, 92, 2, 16, 21, 65]

private def costs :=
  values ![96, 223, 151, 353, 7, 72, 72, 223] ![84, 224, 147, 350, 21, 70, 77, 224]

private def partition (i : Agent) : Assignment :=
  if i.val < 2 then fun e ↦ ![0, 0, 0, 0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 4, 4, 4, 4, 4] e.val
  else fun e ↦ ![1, 2, 3, 4, 0, 0, 0, 1, 2, 3, 4, 4, 4, 0, 1, 2, 3, 4] e.val

private def goodsWitness : Assignment :=
  fun e ↦ ![3, 3, 3, 3, 0, 2, 4, 0, 2, 4, 2, 3, 4, 1, 1, 1, 1, 1] e.val

private def choresWitness : Assignment :=
  fun e ↦ ![3, 3, 3, 3, 0, 2, 4, 0, 2, 4, 3, 3, 4, 1, 1, 1, 1, 1] e.val

private def score (v : Agent → Item → ℕ) (i : Agent) (A : Assignment) (j : Agent) : ℕ :=
  ∑ e ∈ bundle A j, v i e

private def goods (i : Agent) (e : Item) : ℝ := gains i e
private def chores (i : Agent) (e : Item) : ℝ := -(costs i e : ℝ)

private theorem goods_value (i : Agent) (A : Assignment) (j : Agent) :
    bundleValue goods i (bundle A j) = (score gains i A j : ℝ) := by
  simp [bundleValue, goods, score]

private theorem chores_value (i : Agent) (A : Assignment) (j : Agent) :
    bundleValue chores i (bundle A j) = -(score costs i A j : ℝ) := by
  simp [bundleValue, chores, score, Finset.sum_neg_distrib]

private theorem goods_share (i : Agent) : mmsValue Finset.univ goods i = 136 := by
  have h : ∀ a b : Agent, score gains a (partition a) b = 136 := by decide
  apply mmsValue_eq_of_equal_bundles (partition i)
  intro j
  rw [goods_value, h i j]
  norm_num

private theorem chores_share (i : Agent) : mmsValue Finset.univ chores i = -511 := by
  have h : ∀ a b : Agent, score costs a (partition a) b = 511 := by decide
  apply mmsValue_eq_of_equal_bundles (partition i)
  intro j
  rw [chores_value, h i j]
  norm_num

example : IsAlphaMMS (67 / 68) Finset.univ goods goodsWitness := by
  have h : ∀ i : Agent, 134 ≤ score gains i goodsWitness i := by decide
  intro i
  rw [goods_share, goods_value]
  norm_num
  exact_mod_cast h i

example : IsAlphaMMS (74 / 73) Finset.univ chores choresWitness := by
  have h : ∀ i : Agent, score costs i choresWitness i ≤ 518 := by decide
  intro i
  rw [chores_share, chores_value]
  norm_num
  exact_mod_cast h i

end MathEconLib.Examples.FiveAgentMMS
