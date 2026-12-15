/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.EcologicalStress
public import MathEconLibExamples.Macroeconomics.GalorWeil.SustainableGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# A path with growing population, protected stock and positive schooling

The test changes the footprint of computing while leaving its innovation service
unchanged. This assumes that decoupling is technically feasible. It does not price
efficiency improvements or model rationing that also reduces AI capability.
All quantities are synthetic. The inequalities apply at every finite generation.
-/

@[expose] public section

noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Experiment

def limits : Limits := ⟨1 / 2, 1 / 10, 9, 9 / 4, 36⟩

theorem supports : Supports economy (policy (1 / 10)) limits := by
  refine ⟨regular, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try solve | norm_num [policy, limits, renewal, minFlow]
  · intro i hi
    norm_num [minFlow, limits] at hi
    change 0 ≤ min (1 / 10 : ℝ) (i / 5) ∧ min (1 / 10 : ℝ) (i / 5) ≤ 1 / 10
    exact ⟨le_min (by norm_num) (by linarith), min_le_left _ _⟩
  · intro g _
    change (3 / 4 : ℝ) ≤ 9 / 4 * (1 / 3 + 1 / 3 * Return.E g)
    linarith [show 0 ≤ Return.E g from le_max_left _ _]
  · intro g hg
    norm_num [minFlow, limits] at hg
    exact Return.education_active (by linarith : 1 < g)
  · intro g hg
    norm_num [minFlow, limits] at hg
    change (1 / 2 : ℝ) / (1 - 3 / 4) <
      Return.H (Return.E g) g ^ (1 / 2 : ℝ) * (36 * (1 / 2 : ℝ)) ^ (1 - 1 / 2 : ℝ)
    rw [Return.human_capital_choice_high (by linarith : 1 < g),
      show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 9), Real.sqrt_nonneg (9 : ℝ)]

theorem initial_reserve : Reserve economy (policy (1 / 10)) limits equipped := by
  refine ⟨town_above.1, consistent _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [equipped, policy, society, limits, town, renewal]

def cleanPath := run economy (policy (1 / 10)) equipped

theorem clean_all (t : ℕ) : 1 / 2 ≤ (cleanPath t).R ∧ AboveBoth economy (cleanPath t).s := by
  cases t with
  | zero => exact ⟨le_rfl, town_above⟩
  | succ t => exact sustainable_escape supports initial_reserve t

/-- Increasing population is consistent with the protected stock, even with the
original global household optimality test applied at each generation. -/
theorem clean_choices (t : ℕ) {wage : ℝ} (hw : 0 < wage) :
    let P := engine economy (policy (1 / 10)) (cleanPath t)
    let s := (cleanPath t).s
    economy.family.IsChoice (z economy s) wage
      (fun e => economy.h e (rate P s)) (births P s) (school P s) := by
  have v := reserve_all supports initial_reserve t
  exact household regular v.alive (flow_nonneg supports v) (fun _ hg => optimal_school hg) hw

theorem clean_growing (t : ℕ) :
    (9 / 8) * (cleanPath t).s.L ≤ (cleanPath (t + 1)).s.L := by
  let w := cleanPath t
  let Q := engine economy (policy (1 / 10)) w
  have v : Reserve economy (policy (1 / 10)) limits w := reserve_all supports initial_reserve t
  have hi := flow_nonneg supports v
  have hg : 0 ≤ rate Q w.s := hi.trans (rate_ge_flow _ regular v.alive)
  have he : school Q w.s < 1 := (Return.education_bounded hg).2
  have hF : frontier economy < z economy w.s := by
    apply lt_of_not_ge
    intro hle
    exact (clean_all t).2.2.2.ne' (consumption_at_floor regular v.alive hle)
  have htime : time Q (z Q w.s) = 3 / 4 :=
    time_eq_high regular (regular.2.2.2.2.1.trans v.alive.2.2.2.2) hF.le
  have hn : 9 / 8 ≤ births Q w.s := by
    rw [births, htime]
    apply (le_div_iff₀ (positive (engine_regular regular hi) (s := w.s) v.alive).2.1).mpr
    change (9 / 8 : ℝ) * (1 / 3 + 1 / 3 * school Q w.s) ≤ 3 / 4
    linarith
  change 9 / 8 * w.s.L ≤ (run economy (policy (1 / 10)) equipped (t + 1)).s.L
  rw [run_succ]
  exact mul_le_mul_of_nonneg_right hn v.alive.2.2.2.1.le

/-- At the initial date both equipped economies have identical innovation,
schooling and fertility, yet only one can sustain a viable successor. -/
theorem controlled_comparison :
    let a := policy (1 / 10)
    let b := policy (323 / 500)
    engine economy a equipped = engine economy b equipped ∧
    (advance economy a equipped).s.L = (advance economy b equipped).s.L ∧
    (∀ t, 1 / 2 ≤ (cleanPath t).R ∧ AboveBoth economy (cleanPath t).s) ∧
    0 < (advance economy b equipped).R ∧ ¬ viable economy (advance economy b equipped).s :=
  ⟨rfl, rfl, clean_all, high_cap_nonviable⟩

end MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Experiment
end
