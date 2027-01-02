/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ComparativeStatics.ProtectionForecast

/-!
# A deadline reverses the sign of a forecast fee

Exactly one of two essential firms will be hit. Each costs eight to protect
now or three at the second date. Construction normally takes one period.
-/

namespace MathEconLibTest.ProtectionForecastExamples

open MathEconLib.ComparativeStatics.IndustrialResilience

/-- Two firms facing mutually exclusive direct shocks. -/
@[expose] public def pair (time : Bool → ℕ) : ProtectionTiming Bool Bool ℤ where
  exposed := fun _ => ∅
  current := ∅
  essential := .univ
  forecast := fun w => {{w}}
  duration := fun _ => time
  deadline := fun _ => 2
  initial := fun _ => 8
  quote := fun _ _ => 3
  discount := fun _ => 1

example : (pair fun _ => 1).reportCost (fun _ => ()) 0 = 6 := by decide +kernel
example : (pair fun _ => 1).feeLimit id 1 = 3 := by decide +kernel
example : (pair fun _ => 1).feeLimit id 2 = -10 := by decide +kernel
example : (pair fun _ => 0).feeLimit id 3 = -10 := by decide +kernel
example : (pair fun i => if i then 2 else 1).reportCost id 1 = 11 := by decide +kernel

end MathEconLibTest.ProtectionForecastExamples
