/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Choice.Maximizers
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Machine ownership with overflow hired out

Motivated by Iowa State Extension, Ag Decision Maker A3-33,
https://www.extension.iastate.edu/AGDm/crops/html/a3-33.html.
We add a hard seasonal limit on acres worked in-house. Contractors can cover all remaining
acres at a constant rate with identical service. The illustrative figures are annual.

For optional precision application the farmer can also keep a uniform rate for free.
Both the machine and the contractor realize the same added return per treated acre.
The outside option limits the benefit of ownership to the smaller of the service price
and the added return, before operating costs.
-/

@[expose] public section

namespace MathEconLib.Examples.CustomHire

open Preferences

/-- Annual savings relative to hiring every acre. Owners pay fixed costs even at zero use. -/
noncomputable def savings (acres fixed hire run x : ℝ) : ℝ :=
  hire * acres - (fixed + run * x + hire * (acres - x))

/-- A feasible operating choice conditional on ownership, with its attained savings. -/
theorem bestUse (acres cap fixed hire run : ℝ) (ha : 0 ≤ acres) (hc : 0 ≤ cap) :
    ∃ x ∈ Choice.maximizers (Preference.ofUtility (savings acres fixed hire run))
      (Set.Icc 0 (min acres cap)),
      savings acres fixed hire run x = max 0 (hire - run) * min acres cap - fixed := by
  have h := le_min ha hc
  rcases le_total run hire with hr | hr
  · refine ⟨min acres cap, (Choice.mem_maximizers_ofUtility _).2
      ⟨⟨h, le_rfl⟩, ?_⟩, ?_⟩
    · intro y hy
      change savings _ _ _ _ y ≤ savings _ _ _ _ (min acres cap)
      unfold savings
      linarith only [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hy.2)]
    · rw [max_eq_right (sub_nonneg.mpr hr)]
      unfold savings
      linarith
  · refine ⟨0, (Choice.mem_maximizers_ofUtility _).2
      ⟨⟨le_rfl, h⟩, ?_⟩, ?_⟩
    · intro y hy
      change savings _ _ _ _ y ≤ savings _ _ _ _ 0
      unfold savings
      linarith only [mul_nonneg (sub_nonneg.mpr hr) hy.1]
    · rw [max_eq_left (sub_nonpos.mpr hr)]
      unfold savings
      linarith

/-- Some feasible ownership plan matches or beats hiring the entire job exactly when
the maximum operating savings cover the annual ownership charge. -/
theorem canCover_iff (acres cap fixed hire run : ℝ) (ha : 0 ≤ acres) (hc : 0 ≤ cap) :
    (∃ x ∈ Set.Icc 0 (min acres cap), 0 ≤ savings acres fixed hire run x) ↔
      fixed ≤ max 0 (hire - run) * min acres cap := by
  obtain ⟨x, hx, he⟩ := bestUse acres cap fixed hire run ha hc
  rw [Choice.mem_maximizers_ofUtility] at hx
  conv_rhs => rw [← sub_nonneg, ← he]
  exact ⟨fun ⟨_, hy, hs⟩ => hs.trans (hx.2 hy), fun hs => ⟨x, hx.1, hs⟩⟩

/-- At positive per-acre savings both farm size and timely capacity must clear the cutoff. -/
theorem two_thresholds (acres cap fixed hire run : ℝ)
    (ha : 0 ≤ acres) (hc : 0 ≤ cap) (hr : run < hire) :
    (∃ x ∈ Set.Icc 0 (min acres cap), 0 ≤ savings acres fixed hire run x) ↔
      fixed / (hire - run) ≤ acres ∧ fixed / (hire - run) ≤ cap := by
  rw [canCover_iff _ _ _ _ _ ha hc, max_eq_right (sub_nonneg.mpr hr.le),
    ← le_min_iff, div_le_iff₀ (sub_pos.mpr hr), mul_comm]

/-- On 900 acres with a 500-acre window, even the best plan loses two thousand dollars.
An extra hundred acres of capacity brings it exactly to parity. -/
theorem harvest_window :
    (∀ x ∈ Set.Icc (0 : ℝ) (min 900 500), savings 900 12000 45 25 x ≤ -2000) ∧
      savings 900 12000 45 25 500 = -2000 ∧ savings 900 12000 45 25 600 = 0 := by
  refine ⟨fun x hx => ?_, ?_⟩
  · unfold savings
    linarith [hx.2.trans (min_le_right _ _)]
  · norm_num [savings]

/-- Relative to uniform application, a nonowner can earn the positive part of the
precision return less the service fee on every acre. An owner retains that option on
all acres outside the machine's workload. This is the difference in annual profits. -/
noncomputable def precisionGain (acres fixed value fee run x : ℝ) : ℝ :=
  (value - run) * x + max 0 (value - fee) * (acres - x) - fixed -
    max 0 (value - fee) * acres

/-- The option to stay uniform effectively caps the contractor price at the value
of precision application. This identity holds for every proposed workload. -/
theorem precisionGain_eq (acres fixed value fee run x : ℝ) :
    precisionGain acres fixed value fee run x =
      savings acres fixed (min value fee) run x := by
  unfold precisionGain savings
  rcases le_total value fee with h | h
  · rw [min_eq_left h, max_eq_left (sub_nonpos.mpr h)]
    linarith
  · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h)]
    linarith

/-- Exact annual ownership budget against the best alternative, including the
case in which neither operating nor hiring adds value. -/
theorem precision_iff (acres cap fixed value fee run : ℝ) (ha : 0 ≤ acres) (hc : 0 ≤ cap) :
    (∃ x ∈ Set.Icc 0 (min acres cap), 0 ≤ precisionGain acres fixed value fee run x) ↔
      fixed ≤ max 0 (min value fee - run) * min acres cap := by
  simp only [precisionGain_eq]
  exact canCover_iff _ _ _ _ _ ha hc

/-- A dollar of information value and twenty cents of running cost would support
640 dollars on 800 usable acres. A sixty-cent custom quote cuts this to 320. -/
theorem contractor_ceiling (fixed : ℝ) :
    (∃ x ∈ Set.Icc (0 : ℝ) (min 1000 800),
      0 ≤ precisionGain 1000 fixed 1 0.60 0.20 x) ↔ fixed ≤ 320 := by
  rw [precision_iff 1000 800 fixed 1 0.60 0.20 (by norm_num) (by norm_num)]
  norm_num [min_def, max_def]

end MathEconLib.Examples.CustomHire
