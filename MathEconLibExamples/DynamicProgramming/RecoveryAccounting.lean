/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.RecoveryAccounting
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Hypothetical recovery harm ledgers

Three normalized channels: victim harm (0), wrongful-confinement cost (1), and
reintegration shortfall (2). From state false, the illustrative baseline enters
state true (recurrence) forever; both alternatives enter false forever. These
are stipulated transitions, not estimated effects. A less harmful trajectory
on the first channel need not improve all channels.
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability MathEconLib.DynamicProgramming.RecoveryAccounting NNReal

namespace MathEconLib.Examples.RecoveryAccounting

/-- Discount shared by the illustrative policies. -/
def discount : ℝ≥0 := 1 / 2

theorem discount_lt : discount < 1 := by norm_num [discount]

/-- Baseline and alternative fixed transitions. -/
def baselineRow (_ : Bool) : FinDist Bool := FinDist.pure true

/-- Both alternatives have zero probability of entering the recurrence state. -/
def trialRow (_ : Bool) : FinDist Bool := FinDist.pure false

/-- Baseline costs in the three normalized harm channels. -/
def baselineCost (c : Fin 3) (s : Bool) : ℝ :=
  if c = 0 then (if s then 4 else 0) else
  if c = 1 then 1 else if s then 2 else 1

/-- The first alternative reduces recurrence-related harm but raises confinement cost. -/
def badCost (c : Fin 3) (s : Bool) : ℝ :=
  if c = 0 then (if s then 4 else 0) else if c = 1 then 3 else 1

/-- The second alternative decreases all three lifetime costs. -/
def goodCost (c : Fin 3) (s : Bool) : ℝ :=
  if c = 0 then (if s then 4 else 0) else 1 / 2

/-- All stipulated one-period costs are nonnegative. -/
theorem costs_nonneg (c : Fin 3) (s : Bool) :
    0 ≤ baselineCost c s ∧ 0 ≤ badCost c s ∧ 0 ≤ goodCost c s := by
  fin_cases c <;> cases s <;> norm_num [baselineCost, badCost, goodCost]

private theorem baseline_lifetime (cost : Bool → ℝ) :
    lifetime baselineRow cost discount discount_lt false =
      cost false + (discount : ℝ) * (cost true / (1 - (discount : ℝ))) :=
  lifetime_const_successor true cost discount discount_lt false

private theorem trial_lifetime (cost : Bool → ℝ) :
    lifetime trialRow cost discount discount_lt false =
      cost false + (discount : ℝ) * (cost false / (1 - (discount : ℝ))) :=
  lifetime_const_successor false cost discount discount_lt false

/-- Recurrence-related lifetime harm falls by four units, but confinement cost rises by four. -/
theorem bad_improvements :
    improvement baselineRow trialRow baselineCost badCost discount discount_lt false 0 = 4 ∧
    improvement baselineRow trialRow baselineCost badCost discount discount_lt false 1 = -4 := by
  simp only [improvement, baseline_lifetime, trial_lifetime]
  norm_num [baselineCost, badCost, discount]

/-- No nonnegative upfront fee can make this alternative unanimously beneficial. -/
theorem bad_rejected (fee : ℝ) (hf : 0 ≤ fee) :
    ¬ ∀ w : FinDist (Fin 3), fee +
      lifetime trialRow (fun t ↦ w.expect (fun c ↦ badCost c t)) discount discount_lt false ≤
      lifetime baselineRow (fun t ↦ w.expect (fun c ↦ baselineCost c t))
        discount discount_lt false := by
  intro h
  have hh := (robust_fee_iff baselineRow trialRow baselineCost badCost discount discount_lt
    false fee).mp h 1
  rw [bad_improvements.2] at hh
  linarith only [hf, hh]

/-- The other alternative saves respectively four, one and two lifetime cost units. -/
theorem good_improvements :
    improvement baselineRow trialRow baselineCost goodCost discount discount_lt false 0 = 4 ∧
    improvement baselineRow trialRow baselineCost goodCost discount discount_lt false 1 = 1 ∧
    improvement baselineRow trialRow baselineCost goodCost discount discount_lt false 2 = 2 := by
  simp only [improvement, baseline_lifetime, trial_lifetime]
  norm_num [baselineCost, goodCost, discount]

/-- One unit is the exact break-even fee, including equality. -/
theorem good_fee_iff (fee : ℝ) :
    (∀ w : FinDist (Fin 3), fee +
      lifetime trialRow (fun t ↦ w.expect (fun c ↦ goodCost c t)) discount discount_lt false ≤
      lifetime baselineRow (fun t ↦ w.expect (fun c ↦ baselineCost c t)) discount discount_lt false)
    ↔ fee ≤ 1 := by
  rw [robust_fee_iff]
  constructor
  · intro h
    simpa only [good_improvements.2.1] using h 1
  · intro h c
    fin_cases c
    · change fee ≤ improvement baselineRow trialRow baselineCost goodCost discount
        discount_lt false 0
      rw [good_improvements.1]
      linarith only [h]
    · change fee ≤ improvement baselineRow trialRow baselineCost goodCost discount
        discount_lt false 1
      rwa [good_improvements.2.1]
    · change fee ≤ improvement baselineRow trialRow baselineCost goodCost discount
        discount_lt false 2
      rw [good_improvements.2.2]
      linarith only [h]

end MathEconLib.Examples.RecoveryAccounting
