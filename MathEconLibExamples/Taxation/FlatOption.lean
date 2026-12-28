/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import MathEconLib.Taxation.FlatOption
public import MathEconLibExamples.Taxation.Brackets

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Schedule or flat rate: three cases

`scheduleExtraCost T w a τ d = T (w + a * d) - T w - τ * d` is the extra tax cost of the schedule
relative to the flat rate `τ`. The general theorems say the schedule is weakly preferred on an
initial interval of the extra incomes `d ≥ 0`. These cases show the interval can be unbounded, can
consist of ties, or can be bounded.

* No tax and `τ = 1/2`: the extra cost is `-(d/2)`, so the schedule is preferred at every income
  (`zeroTax_scheduleExtraCost_nonpos`) and no threshold `c` separates the two choices
  (`zeroTax_not_exists_switch`).
* A proportional tax `T x = τ * x` with `a = 1`: the extra cost is `0`, a tie at every income
  (`linearTax_scheduleExtraCost`).
* The three-bracket schedule `threeBrackets` (thresholds `1, 3`, rates `0, 1/5, 2/5`), other
  income `1`, full base `a = 1` and flat rate `3/10`: the schedule is weakly preferred exactly on
  `[0, 4]` (`threeBrackets_preference_set`), with a tie at `4`, and the flat rate is strictly
  preferred exactly above `4` (`threeBrackets_scheduleExtraCost_pos_iff`). From `5` on, the
  strict preference also follows from the general theorem `scheduleExtraCost_pos_of_le`
  (`threeBrackets_flat_preferred`).
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.Taxation.FlatOption

open Set MathEconLib.Taxation MathEconLibExamples.Taxation.Brackets

theorem zeroTax_scheduleExtraCost (w a d : ℝ) :
    scheduleExtraCost (fun _ ↦ 0) w a (1 / 2) d = -(d / 2) := by
  simp only [scheduleExtraCost]; ring

/-- With no tax and a flat rate `1/2`, the schedule is weakly preferred at every income. -/
theorem zeroTax_scheduleExtraCost_nonpos {w a d : ℝ} (hd : 0 ≤ d) :
    scheduleExtraCost (fun _ ↦ 0) w a (1 / 2) d ≤ 0 := by
  rw [zeroTax_scheduleExtraCost]; linarith

/-- With no tax and a flat rate `1/2`, no finite threshold separates the incomes where the schedule
is preferred from those where the flat rate is. -/
theorem zeroTax_not_exists_switch (w a : ℝ) :
    ¬∃ c, ∀ d, 0 ≤ d → (scheduleExtraCost (fun _ ↦ 0) w a (1 / 2) d ≤ 0 ↔ d ≤ c) := by
  rintro ⟨c, hc⟩
  have h := (hc (|c| + 1) (by positivity)).1 (zeroTax_scheduleExtraCost_nonpos (by positivity))
  linarith [le_abs_self c]

/-- A proportional tax at the flat rate, on the full base: the two options tie at every income. -/
theorem linearTax_scheduleExtraCost (τ w d : ℝ) :
    scheduleExtraCost (fun x ↦ τ * x) w 1 τ d = 0 := by
  simp only [scheduleExtraCost]; ring

/-- For `threeBrackets` with other income `1`, full base and flat rate `3/10`, the schedule is
weakly preferred exactly up to `4`. -/
theorem threeBrackets_scheduleExtraCost_nonpos_iff {d : ℝ} (hd : 0 ≤ d) :
    scheduleExtraCost threeBrackets.tax 1 1 (3 / 10) d ≤ 0 ↔ d ≤ 4 := by
  simp only [scheduleExtraCost, threeBrackets_tax, max_def]
  split_ifs <;> constructor <;> intro <;> linarith

/-- The flat rate is strictly preferred exactly above `4`. -/
theorem threeBrackets_scheduleExtraCost_pos_iff {d : ℝ} (hd : 0 ≤ d) :
    0 < scheduleExtraCost threeBrackets.tax 1 1 (3 / 10) d ↔ 4 < d := by
  rw [← not_le, threeBrackets_scheduleExtraCost_nonpos_iff hd, not_le]

theorem threeBrackets_preference_set :
    {d ∈ Ici (0 : ℝ) | scheduleExtraCost threeBrackets.tax 1 1 (3 / 10) d ≤ 0} = Icc 0 4 := by
  ext d
  exact ⟨fun h ↦ ⟨h.1, (threeBrackets_scheduleExtraCost_nonpos_iff h.1).1 h.2⟩,
    fun h ↦ ⟨h.1, (threeBrackets_scheduleExtraCost_nonpos_iff h.1).2 h.2⟩⟩

/-- At `4` the two options tie. -/
theorem threeBrackets_scheduleExtraCost_four :
    scheduleExtraCost threeBrackets.tax 1 1 (3 / 10) 4 = 0 := by
  simp only [scheduleExtraCost, threeBrackets_tax]; norm_num [max_def]

theorem threeBrackets_scheduleExtraCost_five :
    scheduleExtraCost threeBrackets.tax 1 1 (3 / 10) 5 = 1 / 10 := by
  simp only [scheduleExtraCost, threeBrackets_tax]; norm_num [max_def]

/-- The general theorem applied: the flat rate is strictly preferred at `5`, hence at every larger
extra income. -/
theorem threeBrackets_flat_preferred {d : ℝ} (hd : 5 ≤ d) :
    0 < scheduleExtraCost threeBrackets.tax 1 1 (3 / 10) d :=
  scheduleExtraCost_pos_of_le (threeBrackets.convexOn_tax monotone_threeBrackets_rate) zero_le_one
    zero_le_one (by norm_num) hd (by rw [threeBrackets_scheduleExtraCost_five]; norm_num)

end MathEconLibExamples.Taxation.FlatOption
