/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.EcologicalEscape
public import MathEconLibExamples.Macroeconomics.GalorWeil.TraditionalConservation
public import MathEconLibExamples.Macroeconomics.GalorWeil.EcologicalOverload
public import MathEconLibExamples.Macroeconomics.GalorWeil.EcologicalContraction
public import MathEconLibExamples.Macroeconomics.GalorWeil.PostShockRecovery
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Can a society avoid a return to subsistence?

This file collects four counterfactuals with the same initial human economy,
knowledge, natural stock and resource law. The initial AI endowment is zero in
the first pair and positive in the second. Each pair changes only the resource
intensity of a given activity. The experiments assume those technologies are
available. They do not impute costs, policy feasibility or historical causality.

* `first_two` and `human_recovery` use human knowledge to save resources. Consumption
  remains slack while schooling is zero for two cohorts. Positive schooling resumes
  endogenously through the population channel.
* `PostShock.shock_return_recovery` compares two paths from the same subsistence
  state. A temporary reduction in withdrawals followed by resource-saving
  production restores positive education and above-subsistence consumption.
* `viable_population_contraction` uses a separate temporary withdrawal to show
  that a return to subsistence can reduce population while both cohorts survive.
* `controlled_comparison` holds initial AI services and household choices fixed.
  The environmental footprint alone separates continued growth from nonviability.
* `finite_failure_of_eventual_overload` concerns an unbounded feedback regime.
  Even a bounded computing footprint can eventually exceed maximum renewal.
  `failure_above_capacity` applies the criterion to every cap above one quarter.
-/

@[expose] public section

noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Experiment

/-- With human knowledge alone the pressure law is 4L/A, so economic productivity
also improves the efficiency of resource use. -/
def conserved (t : ℕ) := humanPath (society 0) t

theorem human_start : HumanBase (society 0) := by
  refine ⟨rfl, consistent _, le_rfl, ?_, ?_, ?_, initial_viable _, ?_⟩
  · norm_num [society]
  · norm_num [society]
  · norm_num [society, town]
  · rw [initial_income]
    norm_num

private theorem school_zero {w : World} (h : HumanBase w) (he : school economy w.s = 0) :
    (protect w).s.e = 0 := by
  have hf : flow (conservation w) w = 0 :=
    autonomous_eq_zero_of_le (by change w.M ≤ 1; rw [h.machines]; norm_num)
  have hu : engine economy (conservation w) w = economy := by simp [engine, hf]
  change school (engine economy (conservation w) w) w.s = 0
  rw [hu]
  exact he

/-- The first two cohorts remain uneducated but can consume above subsistence.
By the second date population is large enough to sustain the innovation threshold. -/
theorem first_two :
    HumanBase (conserved 1) ∧ (conserved 1).s.e = 0 ∧ (conserved 2).s.e = 0 ∧
    HumanReserve (conserved 2) := by
  have he : school economy (society 0).s = 0 := by
    norm_num [school, rate, economy, society, town, Historical.G, Return.E]
  obtain ⟨h₁, hl, ha⟩ := protect_entry human_start he
    (by norm_num [society, town, rate, economy, Historical.G])
  have he₁ := school_zero human_start he
  have hl₁ : (protect (society 0)).s.L = 369 / 400 := by
    rw [hl]
    norm_num [society, town]
  have ha₁ : (protect (society 0)).A = 1983744 / 86375 := by
    rw [ha]
    norm_num [rate, economy, society, town, Historical.G]
  have hschool : school economy (protect (society 0)).s = 0 := by
    unfold school rate
    rw [he₁, hl₁]
    norm_num [economy, Historical.G, Return.E]
  obtain ⟨h₂, hl₂, _⟩ := protect_entry h₁ hschool (by
    unfold rate
    rw [he₁, hl₁, ha₁]
    norm_num [economy, Historical.G])
  have hpop : 2 ≤ (protect (protect (society 0))).s.L := by
    rw [hl₂, hl₁]
    norm_num
  exact ⟨h₁, he₁, school_zero h₁ hschool, h₂, hpop⟩

theorem conserved_from_two (t : ℕ) :
    conserved (t + 2) = humanPath (conserved 2) t := by
  exact Function.iterate_add_apply protect t 2 (society 0)

theorem human_recovery (t : ℕ) :
    1 / 2 ≤ (conserved (t + 3)).R ∧ AboveBoth economy (conserved (t + 3)).s := by
  rw [show t + 3 = t + 1 + 2 by rfl, conserved_from_two]
  exact human_escape first_two.2.2.2 t

theorem human_all (t : ℕ) : HumanBase (conserved t) := by
  match t with
  | 0 => exact human_start
  | 1 => exact first_two.1
  | t + 2 =>
    rw [conserved_from_two]
    exact (human_reserve_all first_two.2.2.2 t).toHumanBase

/-- Both economies start with the same human knowledge and household choices.
One uses a constant amount per person and the other uses 4/A. -/
theorem classical_comparison :
    AboveBoth economy town ∧
    AtMalthusianCorner economy (run economy (policy (1 / 10)) (society 0) 1).s ∧
    (run economy (policy (1 / 10)) (society 0) 2).R = 0 ∧
    (∀ t, 1 / 2 ≤ (conserved t).R ∧ 2 < z economy (conserved t).s) ∧
    (∀ t, AboveBoth economy (conserved (t + 3)).s) :=
  ⟨town_above, no_ai_corner, no_ai_exhausted, fun t => ⟨(human_all t).stock,
    (human_all t).income⟩, fun t => (human_recovery t).2⟩

/-- At renewal rate one, a cap strictly above maximum renewal eventually fails
under the assumed positive feedback, even if the economy initially survives.
This is a one-sided condition. A smaller cap alone does not guarantee survival. -/
theorem failure_above_capacity {cap : ℝ} (hc : 1 / 4 < cap) :
    ∃ t, ¬(viable economy (run economy (policy cap) equipped t).s ∧
      0 < (run economy (policy cap) equipped t).R) := by
  apply finite_failure_of_eventual_overload regular
  all_goals try solve | norm_num [policy, equipped, society]
  · intro I hi
    change 0 ≤ min cap (I / 5)
    exact le_min (by linarith) (by linarith)
  · refine ⟨5 * cap, cap - 1 / 4, by linarith, ?_⟩
    intro I hi
    change 1 / 4 + (cap - 1 / 4) ≤ min cap (I / 5)
    exact le_min (by linarith) (by linarith)

end MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Experiment
end
