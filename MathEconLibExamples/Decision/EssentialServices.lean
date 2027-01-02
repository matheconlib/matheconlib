/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Decision.EssentialServices
public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Backup deliveries to two districts

A single backup unit serves either district. Each district has one unit of demand
and can pay the ordinary bill. A disruption requires an extra three in bill credits.
-/

@[expose] public section

namespace MathEconLib.Decision.EssentialServicesExamples

open MathEconLib.Decision.EssentialServices

/-- Either the named district or both districts lose ordinary service. -/
def districts (both state : Bool) : System Bool Unit ℤ where
  need _ := 1
  ordinary i := if both || i == state then 0 else 1
  funds _ := 1
  bill _ x y := x + 3 * y
  load _ _ := 1
  capacity _ := 1
  need_nonneg _ := by norm_num
  ordinary_nonneg _ := by split <;> norm_num
  load_nonneg _ _ := by norm_num
  bill_mono _ := by intros; linarith

/-- With rotating outages three units of flexible funding suffice and are necessary. -/
theorem rotating_pooled (b : ℤ) :
    (∀ s, ∃ a, (districts false s).Covers a ∧ ∑ i, a i ≤ b) ↔ 3 ≤ b := by
  rw [adaptive_iff]
  norm_num [System.Fits, System.backup, System.credit, pooled, districts,
    Finset.sup'_insert, Finset.sum_insert, Bool.forall_bool]

/-- Separate advance reservations double the funding requirement. -/
theorem rotating_earmarked (b : ℤ) :
    (∃ a, (∑ i, a i) ≤ b ∧ ∀ s, (districts false s).Covers a) ↔ 6 ≤ b := by
  rw [earmarked_iff]
  norm_num [System.Fits, System.backup, System.credit, earmarked, districts,
    Finset.sup'_insert, Finset.sum_insert, Bool.forall_bool]

/-- Simultaneous outages exceed the shared physical limit for every budget. -/
theorem simultaneous_impossible (b : ℤ) :
    ¬ ∀ s, ∃ a, (districts true s).Covers a ∧ ∑ i, a i ≤ b := by
  rw [adaptive_iff]
  norm_num [System.Fits, System.backup, districts, Finset.sum_insert]

end MathEconLib.Decision.EssentialServicesExamples
