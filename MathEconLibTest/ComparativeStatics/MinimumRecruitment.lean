/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/

import MathEconLib.ComparativeStatics.MinimumRecruitment

/-!
# Recruiting a hub versus recruiting both spokes

The hub needs both spokes. Each spoke needs just the hub. Paying for the hub
minimizes headcount, yet paying for both spokes can be cheaper.
-/

open MathEconLib.ComparativeStatics.ThresholdCascade

private def links (i j : Fin 3) : ℕ := if i = 0 ∨ j = 0 then 1 else 0

private def hurdle (i : Fin 3) : ℕ := if i = 0 then 2 else 1

private def quotePrice (p : ℕ) (i : Fin 3) : ℕ := if i = 0 then p else 2

private def market := threshold links hurdle

example : {0} ∈ plans market ∅ := by decide

example : {1, 2} ∈ plans market ∅ := by decide

example : minimumCost market (quotePrice 5) ∅ = 4 := by decide

example : minimumCost market (quotePrice 3) ∅ = 3 := by decide

example : minimumCost market (quotePrice 4) ∅ = 4 := by decide

example : minimumCost market (quotePrice 5) {1} = 2 := by decide

example : minimumCost market (quotePrice 5) {0} = 0 := by decide

example : ¬ ∃ s, Disjoint (∅ : Finset (Fin 3)) s ∧
    outcome market (∅ ∪ s) = Finset.univ ∧ ∑ i ∈ s, quotePrice 5 i ≤ 3 := by
  rw [← minimumCost_le_iff]
  decide
