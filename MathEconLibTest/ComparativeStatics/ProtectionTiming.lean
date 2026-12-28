/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ComparativeStatics.ProtectionTiming
public import Mathlib.Algebra.Order.Field.Rat

/-!
# Discounting versus a construction deadline

The essential firm is safe today. A new shock will hit it directly.
Installation today costs six. A future quote of ten discounted by one half
favors waiting only if the project will finish on time.
-/

namespace MathEconLibTest.ProtectionTimingExamples

open MathEconLib.ComparativeStatics.IndustrialResilience

/-- One firm with an initial price of six and two periods to finish a later order. -/
@[expose] public def project (q : ℚ) (delay : ℕ) : ProtectionTiming (Fin 1) (Fin 1) ℚ where
  exposed := fun _ => ∅
  current := ∅
  essential := {0}
  forecast := fun _ => {{0}}
  duration := fun _ _ => delay
  deadline := fun _ => 2
  initial := fun _ => 6
  quote := fun _ _ => q
  discount := fun _ => 1 / 2

example : (project 10 2).minimum = 5 := by decide +kernel
example : (project 10 3).minimum = 6 := by decide +kernel
example : (project 14 2).minimum = 6 := by decide +kernel
example : (project 12 2).best.card = 2 := by decide +kernel

example : ∀ x ∈ (project 10 3).best, (0 : Fin 1) ∈ x.1 := by
  rw [ProtectionTiming.required_now_iff]
  decide +kernel

example : ∃ x ∈ (project 14 2).best, (0 : Fin 1) ∈ x.1 := by
  apply ((project 14 2).start_optimal_iff 0 (by decide +kernel) (by decide +kernel)).mpr
  decide +kernel

example : ∃ x ∈ (project 10 2).best, (0 : Fin 1) ∉ x.1 := by
  apply ((project 10 2).wait_optimal_iff 0 (by decide +kernel) (by decide +kernel)).mpr
  decide +kernel

-- Identical physical shocks can carry different quotes. The low quote alone
-- would favor waiting, but the other revision makes committing optimal.
private def volatile : ProtectionTiming (Fin 1) Bool ℚ where
  exposed := fun _ => ∅
  current := ∅
  essential := {0}
  forecast := fun _ => {{0}}
  duration := fun _ _ => 1
  deadline := fun _ => 2
  initial := fun _ => 6
  quote := fun w _ => if w then 14 else 10
  discount := fun _ => 1 / 2

example : volatile.minimum = 6 := by decide +kernel

example : (project 12 2).minimum =
    strategicCost (project 12 2).exposed (project 12 2).current (project 12 2).essential
      (project 12 2).initial (project 12 2).revisions_nonempty := by
  apply ProtectionTiming.minimum_eq_strategicCost
  · exact fun _ _ _ => Finset.Subset.rfl
  · intro w i
    exact le_rfl
  · intro w i
    change (1 / 2 : ℚ) * 12 = 6
    decide +kernel

end MathEconLibTest.ProtectionTimingExamples
