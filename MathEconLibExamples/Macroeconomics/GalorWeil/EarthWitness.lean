/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.EarthHouseholds
import Mathlib.Tactic.NormNum

/-!
# A concrete sustainable escape path

Exact rational parameters instantiate the household model, its separate land
constraint, and a unit nonrenewable budget. The witness is mathematical and
does not assert empirical calibration of these parameters.
-/

@[expose] public section
noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Earth.Solar

def baseline : Solar := ⟨3 / 4, 1 / 2, 1, 1 / 5, 20, 32, 1⟩

theorem baseline_escape :
    baseline.Regular ∧ baseline.Ready ∧ baseline.exposure = 2 ∧ baseline.target = 5 / 2 ∧
    (∀ t, 0 < stockPath 1 (1 / 2) (fun i => (1 / 20) * baseline.cohort i) t) ∧
    (∀ y : ℝ, ∃ T : ℕ, ∀ t ≥ T, y < baseline.adult t) ∧
    (∀ T : ℕ, (∑ t ∈ Finset.range T,
      leakagePerService (1 / 1000) (3 / 4) t *
        (baseline.market baseline.cohort t).service) ≤ 1) := by
  have h : baseline.Regular := by constructor <;> norm_num [baseline]
  have hrate : baseline.rate = 1 / 10 := by
    norm_num [Solar.rate, Solar.effort, baseline, activity, weight]
  have hscale : baseline.scale = 1 := by
    norm_num [Solar.scale, baseline, activity, weight]
  have hexposure : baseline.exposure = 2 := by
    rw [Solar.exposure, hrate]
    norm_num [baseline]
  have htarget : baseline.target = 5 / 2 := by rw [Solar.target, hexposure]
  have hupper : baseline.upper = 5 / 2 := by
    rw [Solar.upper, htarget]
    norm_num [baseline]
  have hready : baseline.Ready := by
    rw [Ready, hupper, hscale]
    norm_num [baseline]
  refine ⟨h, hready, hexposure, htarget, ?_, h.adult_unbounded hready, ?_⟩
  · apply (h.land_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [baseline])).mpr
    rw [hexposure]
    norm_num
  · intro T
    apply h.cumulative_bound h.cohort_pos (fun i => (h.bounds i).2)
      (by norm_num) (by norm_num) (by norm_num)
    · rw [hrate, hupper]
      norm_num
    · rw [hrate, hupper, hscale]
      norm_num [baseline]

end MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Earth.Solar
end
