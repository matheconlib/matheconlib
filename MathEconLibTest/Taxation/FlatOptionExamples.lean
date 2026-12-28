/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import MathEconLibExamples

/-! Regression checks of the schedule-or-flat-rate cases, imported through the examples umbrella. -/

public section

namespace MathEconLibTest.Taxation.FlatOptionExamples

open Set MathEconLib.Taxation MathEconLibExamples.Taxation.Brackets
  MathEconLibExamples.Taxation.FlatOption

theorem zeroTax_scheduleExtraCost_pin (w a d : ℝ) :
    scheduleExtraCost (fun _ ↦ 0) w a (1 / 2) d = -(d / 2) :=
  zeroTax_scheduleExtraCost w a d

theorem zeroTax_not_exists_switch_pin (w a : ℝ) :
    ¬∃ c, ∀ d, 0 ≤ d → (scheduleExtraCost (fun _ ↦ 0) w a (1 / 2) d ≤ 0 ↔ d ≤ c) :=
  zeroTax_not_exists_switch w a

theorem linearTax_scheduleExtraCost_pin (τ w d : ℝ) :
    scheduleExtraCost (fun x ↦ τ * x) w 1 τ d = 0 :=
  linearTax_scheduleExtraCost τ w d

theorem threeBrackets_preference_set_pin :
    {d ∈ Ici (0 : ℝ) | scheduleExtraCost threeBrackets.tax 1 1 (3 / 10) d ≤ 0} = Icc 0 4 :=
  threeBrackets_preference_set

theorem threeBrackets_scheduleExtraCost_pos_iff_pin {d : ℝ} (hd : 0 ≤ d) :
    0 < scheduleExtraCost threeBrackets.tax 1 1 (3 / 10) d ↔ 4 < d :=
  threeBrackets_scheduleExtraCost_pos_iff hd

theorem threeBrackets_scheduleExtraCost_four_pin :
    scheduleExtraCost threeBrackets.tax 1 1 (3 / 10) 4 = 0 :=
  threeBrackets_scheduleExtraCost_four

theorem threeBrackets_flat_preferred_pin {d : ℝ} (hd : 5 ≤ d) :
    0 < scheduleExtraCost threeBrackets.tax 1 1 (3 / 10) d :=
  threeBrackets_flat_preferred hd

#print axioms threeBrackets_flat_preferred

end MathEconLibTest.Taxation.FlatOptionExamples

end
