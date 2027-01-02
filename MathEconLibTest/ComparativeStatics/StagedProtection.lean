/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ComparativeStatics.StagedProtection

/-!
# Preparation pays despite no discount

A direct shock hits one of two essential firms. The report leaves one period
to finish construction. Only prepared projects can be completed that quickly.
-/

namespace MathEconLibTest.StagedProtectionExamples

open MathEconLib.ComparativeStatics.IndustrialResilience

/-- Completing a prepared project costs six in addition to its fee. -/
@[expose] public def pair (fee : ℕ) : StagedProtection Bool Bool ℕ where
  base := {
    exposed := fun _ => ∅
    current := ∅
    essential := .univ
    forecast := fun w => {{w}}
    duration := fun _ _ => 2
    deadline := fun _ => 1
    initial := fun _ => 8
    quote := fun _ _ => 8
    discount := fun _ => 1 }
  fee := fun _ => fee
  remaining := fun _ _ => 1
  finish := fun _ _ => 6

example : (pair 2).cost id 0 ∅ = 16 := by decide +kernel
example : (pair 2).cost id 0 {true} = 16 := by decide +kernel
example : (pair 2).cost id 0 .univ = 10 := by decide +kernel
example : (pair 2).cost (fun _ => ()) 0 .univ = 16 := by decide +kernel

example : ∃ a, true ∈ a ∧ ∀ b, (pair 5).cost id 0 a ≤ (pair 5).cost id 0 b := by
  rw [StagedProtection.prepare_iff]
  decide +kernel

example : (pair 5).cost id 0 ∅ = (pair 5).cost id 0 .univ := by decide +kernel
example : (pair 6).without id 0 true < (pair 6).preparedBase id 0 true + 6 := by
  decide +kernel

-- A pure discount breaks the common-order result.
example : (pair 1).cost (fun _ => ()) 0 .univ < (pair 1).cost (fun _ => ()) 0 ∅ := by
  decide +kernel

end MathEconLibTest.StagedProtectionExamples
