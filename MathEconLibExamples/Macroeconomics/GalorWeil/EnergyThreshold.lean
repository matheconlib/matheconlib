/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.EnergyResearch
public import MathEconLibExamples.Macroeconomics.GalorWeil.EnvironmentalThreshold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal deployment and the probability of crossing an income threshold

The probability weights the actual successful and failed ecological transitions.
The household transition uses the fixed parental model; a realized energy design
changes environmental pressure. The income is potential income from that transition.
-/

@[expose] public section
noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Energy

def incomeChance (P : Model) (s : State) (r R y : ℝ)
    (m : Market) (j : Project) (dirty : ℝ) : ℝ := by
  classical
  exact chance m j * (if y < z P (resourceStep P s r R (draw m j dirty true)) then 1 else 0) +
    (1 - chance m j) * (if y < z P (resourceStep P s r R (draw m j dirty false)) then 1 else 0)

theorem incomeChance_of_failure {P : Model} {s : State} {r R y : ℝ}
    {m : Market} {j : Project} {dirty : ℝ}
    (hr : P.Regular) (hv : viable P s) (hR : 0 < R) (hy : 0 < y)
    (hf : budget P s r R y ≤ draw m j dirty false) :
    incomeChance P s r R y m j dirty =
      if draw m j dirty true < budget P s r R y then chance m j else 0 := by
  classical
  unfold incomeChance
  simp only [income_gt_iff hr hv hR hy]
  simp only [not_lt.mpr hf, ite_false, mul_zero, add_zero]
  split_ifs <;> simp

theorem incomeChance_eq_chance_iff {P : Model} {s : State} {r R y : ℝ}
    {m : Market} {j : Project} {dirty : ℝ}
    (hr : P.Regular) (hv : viable P s) (hR : 0 < R) (hy : 0 < y)
    (hf : budget P s r R y ≤ draw m j dirty false) (hc : chance m j ≠ 0) :
    incomeChance P s r R y m j dirty = chance m j ↔
      draw m j dirty true < budget P s r R y := by
  classical
  rw [incomeChance_of_failure hr hv hR hy hf]
  by_cases h : draw m j dirty true < budget P s r R y
  · simp [h]
  · simp [h, Ne.symm hc]

/-- The pressure shortfall must fit strictly within the full deployment saving.
The strict boundary matches the strict income threshold. -/
theorem draw_lt_iff {m : Market} {j : Project} {dirty target : ℝ}
    (hk : 0 < j.installation) (ha : 0 < j.avoided)
    (hB : 0 ≤ dirty + computing j (effort m j) - target)
    (hB1 : dirty + computing j (effort m j) - target < j.avoided) :
    draw m j dirty true < target ↔
      j.installation * (dirty + computing j (effort m j) - target) <
        j.avoided * margin m j := by
  have hq : 0 ≤ (dirty + computing j (effort m j) - target) / j.avoided :=
    div_nonneg hB ha.le
  have hq1 : (dirty + computing j (effort m j) - target) / j.avoided < 1 :=
    (div_lt_iff₀ ha).mpr (by simpa using hB1)
  calc
    draw m j dirty true < target ↔
        (dirty + computing j (effort m j) - target) / j.avoided < deploy m j := by
      rw [div_lt_iff₀ ha]
      simp only [draw, ite_true]
      constructor <;> intro h <;> nlinarith
    _ ↔ j.installation * ((dirty + computing j (effort m j) - target) / j.avoided) <
        margin m j := choose_gt_iff hk hq hq1
    _ ↔ _ := by
      rw [← mul_div_assoc, div_lt_iff₀ ha, mul_comm (margin m j) j.avoided]

theorem incomeChance_threshold {P : Model} {s : State} {r R y : ℝ}
    {m : Market} {j : Project} {dirty : ℝ}
    (hr : P.Regular) (hv : viable P s) (hR : 0 < R) (hy : 0 < y)
    (hk : 0 < j.installation) (ha : 0 < j.avoided)
    (hB : 0 ≤ dirty + computing j (effort m j) - budget P s r R y)
    (hB1 : dirty + computing j (effort m j) - budget P s r R y < j.avoided) :
    incomeChance P s r R y m j dirty =
      if j.installation * (dirty + computing j (effort m j) - budget P s r R y) <
        j.avoided * margin m j then chance m j else 0 := by
  classical
  have hf : budget P s r R y ≤ draw m j dirty false := by
    simpa [draw] using sub_nonneg.mp hB
  rw [incomeChance_of_failure hr hv hR hy hf]
  simp only [draw_lt_iff hk ha hB hB1]

theorem draw_nonneg {m : Market} {j : Project} {dirty : ℝ}
    (ha : 0 ≤ j.avoided) (hd : j.avoided ≤ dirty) (hf : 0 ≤ j.footprint)
    (success : Bool) : 0 ≤ draw m j dirty success := by
  have hx : deploy m j ≤ 1 := (choose_feasible (margin m j) j.installation).2
  have hs : j.avoided * deploy m j ≤ j.avoided := by
    simpa using mul_le_mul_of_nonneg_left hx ha
  have hc : 0 ≤ computing j (effort m j) := by
    unfold computing
    positivity
  cases success <;> simp only [draw, Bool.false_eq_true, ite_false, ite_true]
  · linarith
  · linarith

end MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Energy
end
