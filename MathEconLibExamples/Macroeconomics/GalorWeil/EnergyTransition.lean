/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.EnergySelection
public import MathEconLibExamples.Macroeconomics.GalorWeil.EnergyReserve
public import MathEconLibExamples.Macroeconomics.GalorWeil.EnergyIncentives
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# From research incentives to a permanent escape from subsistence

Start from the same viable household corner. Conditional on a fixed market
and access to research services, the entrant optimizes research direction,
effort and deployment. Every success in the priced experiments lies in the
verified recovery region. Qualification probabilities stay fixed. Actual
generation costs, accident rates and the feasibility of the assumed
qualification and delivery dates require separate evidence.

* `optimal_direction` gives the private switch threshold for solar assistance.
* `optimal_alignment` verifies the common-prize comparison on that whole path.
* `energy_transition` links three research menus to permanent recovery.
* `unpriced` establishes failure of either design at the zero externality price.
-/

@[expose] public section
noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Energy.Town

open Experiment Experiment.PostShock

theorem nuclear_assisted_probability :
    recoveryProbability market assistedNuclear = 9 / 20 := by
  have hs : Recovers (draw market assistedNuclear d true) := by
    rw [assisted_draw]
    exact recovers_range (by norm_num) le_rfl
  rw [recoveryProbability_eq_chance hs (exhausted assisted_exhaustion), chance, assisted_effort]
  norm_num [assistedNuclear, assist, nuclear]

theorem solar_unclipped {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    0 ≤ (solar a).pass * prize market (solar a) ∧
    (solar a).pass * prize market (solar a) ≤ cost market (solar a) := by
  rw [solar_prize, solar_cost]
  have hl : 13 / 16 ≤ 13 / (16 * a) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  change 0 ≤ 4 / 5 * (5 / 8 : ℝ) ∧ 4 / 5 * (5 / 8 : ℝ) ≤ 13 / (16 * a) + 3 / 16
  constructor <;> linarith

theorem solar_recovers {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    Recovers (draw market (solar a) d true) := by
  have he : effort market (solar a) ≤ 1 / 2 := by
    rw [solar_effort ha ha1, div_le_iff₀ (by linarith : 0 < 13 + 3 * a)]
    linarith
  have hn : 0 ≤ effort market (solar a) := (choose_feasible _ _).1
  have hs : (effort market (solar a)) ^ 2 ≤ 1 / 4 := by nlinarith
  have hd : draw market (solar a) d true =
      3 / 128 + 1 / 16 * effort market (solar a) ^ 2 / 2 := by
    rw [draw, solar_deploy]
    simp only [computing, ite_true, solar, Δ]
    ring
  rw [hd]
  exact recovers_range (by linarith [sq_nonneg (effort market (solar a))]) (by linarith)

theorem failed_research {j : Project} (h : Admissible market j) :
    ¬ Recovers (draw market j d false) := by
  have hc : 0 ≤ computing j (effort market j) :=
    div_nonneg (mul_nonneg h.footprint (sq_nonneg _)) (by norm_num)
  have hd : d ≤ draw market j d false := by
    simp only [draw, Bool.false_eq_true, ite_false, sub_zero]
    linarith
  apply exhausted
  apply le_antisymm _ (stockNext_nonneg _ _ _)
  rw [← inaction_exhausts]
  exact max_le_max le_rfl (by
    change shocked.R + renewal 1 shocked.R - draw market j d false ≤
      shocked.R + renewal 1 shocked.R - d
    linarith)

/-- This orders projects at their own private effort. A planner choosing the
intensity of research would face a different problem. -/
theorem optimal_alignment {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {j : Project}
    (hj : pair (solar a) nuclear j) :
    Wins market (pair (solar a) nuclear) j ↔
      ∀ l, pair (solar a) nuclear l →
        recoveryProbability market l ≤ recoveryProbability market j := by
  have had : ∀ l, pair (solar a) nuclear l → Admissible market l := by
    intro l hl
    rcases hl with rfl | rfl
    · exact solar_admissible ha
    · exact nuclear_admissible
  apply wins_iff_recovery (V := 5/8) hj had
  · intro l hl
    rcases hl with rfl | rfl
    · exact solar_unclipped ha ha1
    · rw [nuclear_prize, nuclear_cost]
      norm_num [nuclear]
  · intro l hl
    rcases hl with rfl | rfl
    · exact solar_recovers ha ha1
    · rw [nuclear_success_draw]
      exact recovers_reduced
  · exact fun l hl => failed_research (had l hl)
  · norm_num
  · intro l hl
    rcases hl with rfl | rfl
    · exact solar_prize a
    · exact nuclear_prize

theorem energy_transition :
    AtMalthusianCorner economy shocked.s ∧
    (Wins market (pair (solar (13/29)) nuclear) nuclear ∧
      recoveryProbability market nuclear = 9 / 40) ∧
    (Wins market (pair (solar 1) nuclear) (solar 1) ∧
      recoveryProbability market (solar 1) = 2 / 5) ∧
    (Wins market (pair (solar 1) assistedNuclear) assistedNuclear ∧
      recoveryProbability market assistedNuclear = 9 / 20) ∧
    (∀ j, pair (solar 1) nuclear j → recoveryProbability zeroPrice j = 0) :=
  ⟨entered_corner, ⟨choices.1, unassisted_probability⟩,
    ⟨choices.2.1, assisted_probability⟩, ⟨choices.2.2, nuclear_assisted_probability⟩,
    fun _ hj => unpriced hj⟩

end MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Energy.Town
end
