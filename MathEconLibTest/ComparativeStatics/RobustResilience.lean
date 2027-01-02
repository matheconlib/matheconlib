/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/

import MathEconLib.ComparativeStatics.RobustResilience

/-!
# Alternative supplier disruptions

Suppliers 0 and 1 each cost 2 to protect. Their essential customer costs 3.
With either loss fatal, the separate optima each cost 2, their union costs 4,
and a common shield costs 3. With redundant inputs, either shock alone is harmless.
-/

open MathEconLib.ComparativeStatics IndustrialResilience ThresholdCascade

private def input (i j : Fin 3) : ℕ := if i = 2 ∧ j ≠ 2 then 1 else 0

private def exposure (n : ℕ) := threshold input (fun _ => n)

private def price (i : Fin 3) : ℕ := if i = 2 then 3 else 2

private def alternatives : Finset (Finset (Fin 3)) := {{0}, {1}}

example : optimalBoundaries (exposure 1) {0} {2} price = {{0}} := by decide

example : optimalBoundaries (exposure 1) {1} {2} price = {{1}} := by decide

example : robustCost (exposure 1) alternatives {2} price = 3 := by decide

example : optimalShields (exposure 1) alternatives {2} price = {{2}} := by decide

example : robustCost (exposure 2) alternatives {2} price = 0 := by decide

example : minimumProtection (exposure 2) {0, 1} {2} price = 2 := by decide

example : robustCost (exposure 1) ∅ {2} price = 0 := by decide

example : optimalShields (exposure 1) alternatives {2} (fun i => if i = 2 then 4 else 2) =
    {{2}, {0, 1}} := by decide

example : ¬ ∃ s, (∀ a ∈ alternatives, Disjoint {2} (failures (exposure 1) a s)) ∧
    ∑ i ∈ s, price i ≤ 2 := by
  rw [← robustCost_le_iff]
  decide

example {ι R : Type*} [DecidableEq ι] [Fintype ι] [AddCommMonoid R] [LinearOrder R]
    [AddLeftMono R] (e : Finset ι → Finset ι) (f g : Finset (Finset ι)) (k d : Finset ι)
    (p : ι → R) (hm : Monotone e) (hp : ∀ i, 0 ≤ p i)
    (hc : ∀ b ∈ g, ∃ a ∈ f, b \ a ⊆ d) :
    robustCost e g k p ≤ robustCost e f k p + ∑ i ∈ d, p i :=
  robustCost_le_add_cover e f k p g d hm hp hc

-- Two revised supplier scenarios now hit the same essential customer.
private def revisedShocks : Finset (Finset (Fin 3)) := {{0, 2}, {1, 2}}

example : ∀ b ∈ revisedShocks, ∃ a ∈ alternatives, b \ a ⊆ ({2} : Finset (Fin 3)) := by
  decide

-- The common protection costs three once. With redundant suppliers the old bill was zero.
example : robustCost (exposure 2) revisedShocks {2} price =
    robustCost (exposure 2) alternatives {2} price + ∑ i ∈ ({2} : Finset (Fin 3)), price i := by
  decide

-- Covering the union of shocks alone is insufficient. Each old scenario loses one supplier,
-- while a new simultaneous loss disables the essential customer.
example : robustCost (exposure 2) {{0, 1}} {2} price >
    robustCost (exposure 2) alternatives {2} price := by decide
