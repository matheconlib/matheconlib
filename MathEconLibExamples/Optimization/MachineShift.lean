/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# What is an extra machine shift worth?

A shop selects one indivisible run. The first shift contributes `d` net of setup and the
second adds `u`. The first shift can earn less because a setup charge is paid only once.
There is no mixing across runs. At capacity one, the cost of losing a shift and the gain
from adding one need not agree.

We price unused capacity at a common rent `p` and compare **all** runs, including the
two-shift run that is infeasible today. The best upper bound on current profit can exceed
attained profit. We compute the least overstatement and exhibit a rent attaining it.
-/

@[expose] public section

namespace MathEconLib.Examples.Optimization.MachineShift

open MathEconLib.Optimization

/-- Mutually exclusive production runs. -/
inductive Run where
  | idle
  | single
  | double

open Run

/-- Available shifts `c` minus the selected run length is the only constraint residual. -/
noncomputable def shop (d u c : ℝ) : ConstrainedProgram Run Unit Empty where
  objective
    | idle => 0
    | single => d
    | double => d + u
  ineq _ x := c - match x with
    | idle => 0
    | single => 1
    | double => 2
  eq := Empty.elim

variable {d u p ε : ℝ}

/-- With nonnegative increments, using all available shifts is optimal at each budget. -/
theorem optimal_runs (hd : 0 ≤ d) (hu : 0 ≤ u) :
    idle ∈ (shop d u 0).solutions ∧ single ∈ (shop d u 1).solutions ∧
      double ∈ (shop d u 2).solutions := by
  simp only [ConstrainedProgram.mem_solutions_iff]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  all_goals
    first
    | solve | norm_num [ConstrainedProgram.feasible, shop]
    | intro x hx
      have h := hx.1 ()
      cases x <;> norm_num [shop] at h <;> norm_num [shop] <;> linarith

/-- The gain between any two optimal plans at capacities one and two is exactly `u`. -/
theorem extra_shift (hd : 0 ≤ d) (hu : 0 ≤ u) {x y : Run}
    (hx : x ∈ (shop d u 1).solutions) (hy : y ∈ (shop d u 2).solutions) :
    (shop d u 2).objective y - (shop d u 1).objective x = u := by
  obtain ⟨_, hs, ht⟩ := optimal_runs hd hu
  rw [ConstrainedProgram.mem_solutions_iff] at hx hy hs ht
  rw [le_antisymm (ht.2 hy.1) (hy.2 ht.1), le_antisymm (hs.2 hx.1) (hx.2 hs.1)]
  simp [shop]

/-- A uniform allowance above one-shift profit for the Lagrangian over the whole menu. -/
def Bounds (d u p ε : ℝ) : Prop :=
  0 ≤ p ∧ ∀ x, (shop d u 1).lagrangian (fun _ ↦ p) Empty.elim x ≤ d + ε

/-- Each run imposes one restriction on the allowance or the price. -/
theorem bounds_iff : Bounds d u p ε ↔
    0 ≤ p ∧ 0 ≤ ε ∧ u - ε ≤ p ∧ p ≤ d + ε := by
  have hall (P : Run → Prop) : (∀ x, P x) ↔ P idle ∧ P single ∧ P double :=
    ⟨fun h ↦ ⟨h _, h _, h _⟩, by rintro ⟨a, b, c⟩ (_ | _ | _) <;> assumption⟩
  rw [Bounds, hall]
  simp only [ConstrainedProgram.lagrangian, shop, Finset.univ_unique, Finset.sum_singleton,
    Finset.univ_eq_empty, Finset.sum_empty, and_congr_right_iff]
  intro _
  constructor <;> rintro ⟨i, j, k⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

/-- Exactly the interval from the expansion gain to the contraction loss supports the run. -/
theorem supports_iff (hu : 0 ≤ u) : Bounds d u p 0 ↔ p ∈ Set.Icc u d := by
  simp only [bounds_iff, sub_zero, add_zero, Set.mem_Icc]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hu.trans h.1, le_rfl, h⟩⟩

/-- Half the positive increase in marginal contribution is unavoidable and sufficient.
The midpoint rent attains the bound even when the supporting interval is empty. -/
theorem least_allowance (hd : 0 ≤ d) (hu : 0 ≤ u) :
    IsLeast {ε | ∃ p, Bounds d u p ε} (max 0 ((u - d) / 2)) := by
  constructor
  · refine ⟨(d + u) / 2, bounds_iff.mpr ?_⟩
    have h := le_max_right (0 : ℝ) ((u - d) / 2)
    exact ⟨by linarith, le_max_left _ _, by linarith, by linarith⟩
  · rintro ε ⟨p, hp⟩
    obtain ⟨_, he, hl, hr⟩ := bounds_iff.mp hp
    exact max_le he (by linarith)

/-- When setup is paid only once, the least overstatement is half the setup cost.
At this allowance the rent is uniquely determined. -/
theorem setup_gap {margin setup : ℝ} (hs : 0 ≤ setup) (hm : setup ≤ margin) :
    IsLeast {ε | ∃ p, Bounds (margin - setup) margin p ε} (setup / 2) ∧
      ∀ p, Bounds (margin - setup) margin p (setup / 2) ↔ p = margin - setup / 2 := by
  constructor
  · have h := least_allowance (sub_nonneg.mpr hm) (hs.trans hm)
    rwa [show max 0 ((margin - (margin - setup)) / 2) = setup / 2 from
      (max_eq_right (by linarith)).trans (by linarith)] at h
  · intro p
    rw [bounds_iff]
    constructor
    · rintro ⟨_, _, hl, hr⟩
      linarith
    · rintro rfl
      exact ⟨by linarith, by linarith, le_rfl, by linarith⟩

/- A binding machine with diminishing returns admits a range of supporting rents. -/
example : Bounds 10 4 7 0 := (supports_iff (by norm_num)).mpr (by norm_num [Set.mem_Icc])

/- Gross margin 10 per shift with setup 6. No exact supporting rent exists. -/
example : ¬ ∃ p, Bounds 4 10 p 0 := by
  simp only [supports_iff (by norm_num : (0 : ℝ) ≤ 10), Set.mem_Icc]
  rintro ⟨p, hl, hr⟩
  linarith

example : IsLeast {ε | ∃ p, Bounds 4 10 p ε} 3 := by
  convert least_allowance (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (0 : ℝ) ≤ 10) using 1
  norm_num

end MathEconLib.Examples.Optimization.MachineShift
