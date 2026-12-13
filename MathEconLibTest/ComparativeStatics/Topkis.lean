/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.ComparativeStatics.Topkis
import Mathlib.Tactic.NormNum

/-!
# Boundary examples for the cardinal Topkis bridge

The cardinal hypotheses of Topkis (1978) are strictly stronger than the ordinal hypotheses of
Milgrom and Shannon (1994):

* `diamond` is quasisupermodular but not supermodular: each coordinate alone is worth `10`,
  both together only `11`, so the cardinal inequality fails at the two atoms while every
  ordinal comparison still goes the right way.
* `shrinkingGain` has the single crossing property but not increasing differences: the larger
  action stays strictly better, but its gain shrinks from `10` to `1`.

`multiplicative` is a positive control: it is supermodular at every parameter, has increasing
differences, and its maximizers rise by
`strongSetLE_ofValue_of_supermodular_of_increasingDifferences`.
-/

@[expose] public section

namespace MathEconLibTest.ComparativeStatics.Topkis

open MathEconLib.ComparativeStatics MathEconLib.Choice MathEconLib.Preferences

/-! ## Quasisupermodular but not supermodular -/

/-- On the diamond `Bool × Bool`: nothing is worth `0`, either atom alone `10`, both `11`. -/
def diamond (p : Bool × Bool) : ℝ :=
  (if p.1 then 10 else 0) + (if p.2 then 10 else 0) - (if p.1 && p.2 then 9 else 0)

theorem quasisupermodular_diamond : Quasisupermodular (Preference.ofUtility diamond) := by
  rw [quasisupermodular_ofUtility_iff]
  constructor <;> intro x y <;> obtain ⟨a, b⟩ := x <;> obtain ⟨c, d⟩ := y <;>
    cases a <;> cases b <;> cases c <;> cases d <;> norm_num [diamond]

theorem not_supermodular_diamond : ¬Supermodular diamond := by
  intro h
  have h' := h (true, false) (false, true)
  norm_num [diamond] at h'

/-! ## Single crossing but not increasing differences -/

/-- The larger action is worth `10` at the low parameter and `1` at the high parameter; the
smaller action is always worth `0`. -/
def shrinkingGain (x t : Bool) : ℝ := if x then if t then 1 else 10 else 0

theorem singleCrossing_shrinkingGain :
    SingleCrossing fun t ↦ Preference.ofUtility (shrinkingGain · t) := by
  rw [singleCrossing_ofUtility_iff]
  constructor <;> intro x y t t' hxy ht <;> cases x <;> cases y <;> cases t <;> cases t' <;>
    simp_all [shrinkingGain, Bool.le_iff_imp]

theorem not_increasingDifferences_shrinkingGain : ¬IncreasingDifferences shrinkingGain := by
  intro h
  have h' := h (x := false) (y := true) (t := false) (t' := true) (by decide) (by decide)
  norm_num [shrinkingGain] at h'

/-! ## Positive control -/

/-- The larger action pays the parameter multiplier: `1` at the low parameter, `2` at the
high parameter. -/
def multiplicative (x t : Bool) : ℝ := (if x then 1 else 0) * (if t then 2 else 1)

theorem supermodular_multiplicative (t : Bool) : Supermodular (multiplicative · t) := by
  intro x y
  cases x <;> cases y <;> cases t <;> norm_num [multiplicative]

theorem increasingDifferences_multiplicative : IncreasingDifferences multiplicative := by
  intro x y t t' hxy ht
  cases x <;> cases y <;> cases t <;> cases t' <;>
    simp_all [multiplicative, Bool.le_iff_imp]

/-- Topkis's conclusion for `multiplicative`, through the bridge: maximizers on the whole
action set rise in the strong set order from the low parameter to the high parameter. -/
theorem strongSetLE_multiplicative :
    StrongSetLE (ChoiceFunction.ofValue (multiplicative · false) Set.univ)
      (ChoiceFunction.ofValue (multiplicative · true) Set.univ) :=
  strongSetLE_ofValue_of_supermodular_of_increasingDifferences supermodular_multiplicative
    increasingDifferences_multiplicative (by decide) (fun _ _ _ _ ↦ ⟨trivial, trivial⟩)

end MathEconLibTest.ComparativeStatics.Topkis
