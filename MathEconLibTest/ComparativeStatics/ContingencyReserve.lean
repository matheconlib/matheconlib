/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/

import MathEconLib.ComparativeStatics.ContingencyReserve

/-!
# Completing an installed supplier shield

When the forecast expands, the cost of keeping a protected supplier depends
on whether the essential customer was also an optimal initial choice.
-/

open MathEconLib.ComparativeStatics.IndustrialResilience
open MathEconLib.ComparativeStatics.ThresholdCascade

private def input (i j : Fin 3) : ℕ := if i = 2 ∧ j ≠ 2 then 1 else 0
private def e := threshold input (fun _ => 1)
private def p (i : Fin 3) : ℕ := if i = 2 then 3 else 2
private def shocks : Finset (Finset (Fin 3)) := {{0}, {1}}

-- Hardening supplier 0 is optimal under the original forecast.
example : {0} ∈ optimalShields e {{0}} {2} p := by decide
-- Starting afresh, protect the customer for three. With 0 installed, pay two more.
example : robustCost e shocks {2} p = 3 := by decide
example : reserveCost e shocks {2} {0} p = 2 := by decide
example : robustCost e shocks {2} p < p 0 + reserveCost e shocks {2} {0} p := by decide
example : ¬ ∃ d : Finset (Fin 3), Disjoint ({0} : Finset (Fin 3)) d ∧
    (∀ a ∈ shocks, Disjoint ({2} : Finset (Fin 3)) (failures e a ({0} ∪ d))) ∧
    ∑ i ∈ d, p i ≤ 1 := by
  rw [← reserveCost_le_iff e shocks {2} {0} p (threshold_mono input _ (fun _ _ => Nat.zero_le _))]
  decide
example : reserveCost e shocks {2} {2} p = 0 := by decide
example : reserveCost e shocks {2} ∅ p = 3 := by decide
example : reserveCost e ∅ {2} {0} p = 0 := by decide
example : reserveCost e shocks {2} {0} (fun i => if i = 1 then 0 else p i) = 0 := by decide

-- When the customer costs four, an optimal tied plan retains the installed supplier.
example : ∃ s ∈ optimalShields e shocks {2} (fun i => if i = 2 then (4 : ℕ) else 2),
    ({0} : Finset (Fin 3)) ⊆ s := by
  refine ⟨{0, 1}, ?_, ?_⟩ <;> decide

-- The old tie can force a bill of four even though protecting the customer costs two.
private def equalPrice (_ : Fin 3) : ℕ := 2

example : {0} ∈ optimalShields e {{0}} {2} equalPrice ∧
    {2} ∈ optimalShields e {{0}} {2} equalPrice ∧
    robustCost e shocks {2} equalPrice = 2 ∧
    reserveCost e shocks {2} {0} equalPrice = 2 ∧
    reserveCost e shocks {2} {2} equalPrice = 0 := by decide

example : (∑ i ∈ ({0} : Finset (Fin 3)), equalPrice i) +
    reserveCost e shocks {2} {0} equalPrice =
    robustCost e shocks {2} equalPrice + robustCost e shocks {2} equalPrice := by decide

-- Apply the bound to the attaining supplier choice, including forecast dominance.
example : (∑ i ∈ ({0} : Finset (Fin 3)), equalPrice i) +
    reserveCost e shocks {2} {0} equalPrice ≤
    robustCost e shocks {2} equalPrice + robustCost e shocks {2} equalPrice :=
  installed_add_reserve_le_twice e shocks {2} {0} equalPrice
    (threshold_mono input _ (fun _ _ => Nat.zero_le _)) (fun _ => Nat.zero_le _)
    {{0}} (by decide) (by decide)

-- Dropping the old shock entirely invalidates the bound even with an old optimum.
example : {0} ∈ optimalShields e {{0}} {2} equalPrice ∧
    (∑ i ∈ ({0} : Finset (Fin 3)), equalPrice i) + reserveCost e ∅ {2} {0} equalPrice >
      robustCost e ∅ {2} equalPrice + robustCost e ∅ {2} equalPrice := by decide
