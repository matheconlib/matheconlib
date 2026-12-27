/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/

import MathEconLib.ComparativeStatics.AdaptiveResilience

/-!
# Pricing a supplier warning

Either supplier can disable customer 2. Advance customer protection costs 3.
Emergency supplier protection costs 2 each. A revealing warning lets the planner
protect just the threatened supplier. Without the warning, reconstruction costs
can make protecting both suppliers preferable to shielding only the customer.
-/

open MathEconLib.ComparativeStatics IndustrialResilience ThresholdCascade

private def exposed := threshold (fun i j : Fin 3 => if i = 2 ∧ j ≠ 2 then 1 else 0)
  (fun _ => (1 : ℕ))

private def shocks : Finset (Finset (Fin 3)) := {{0}, {1}}

private def bill (repair : ℕ) := recoveryBill exposed
  (fun i => if i = 2 then 3 else 5) (fun i => if i = 2 then 6 else 2) (fun _ => repair)

private def cost (warning : Finset (Fin 3) → Bool) (repair : ℕ) :=
  adaptiveCost exposed shocks {2} warning (bill repair) (by decide)

example : cost (fun _ => false) 0 = 3 := by decide

example : cost (fun a => decide (0 ∈ a)) 0 = 2 := by decide

example : cost (fun _ => false) 2 = 4 := by decide

example : cost (fun a => decide (0 ∈ a)) 2 = 2 := by decide

example : bill 0 {2} {0, 2} {0} = 5 := by decide

example : ∃ initial : Finset (Fin 3), ∃ policy : Bool → Finset (Fin 3),
    (∀ y, initial ⊆ policy y) ∧ ∀ a ∈ shocks,
      Disjoint {2} (failures exposed a (policy (decide (0 ∈ a)))) ∧
      bill 2 initial (policy (decide (0 ∈ a))) a + 2 ≤ cost (fun _ => false) 2 := by
  exact (warningFee_iff exposed shocks {2} (fun a => decide (0 ∈ a)) (fun _ => false)
    (fun _ => false) (fun _ _ => rfl) (bill 2) (by decide) 2).mp (by decide)
