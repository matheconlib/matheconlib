/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.ReturnSteadyShape
public import MathEconLibExamples.Macroeconomics.GalorWeil.ReturnEpoch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A synthetic economy for a schooling stress test

The parameters and initial town define a synthetic stress test. They are not
historical data or a fit to calendar dates. Schooling globally maximizes human
capital per unit of child time. The A4 inequalities concern only the initial
population scale. The proof makes no uniform A4 claim along the population path.
-/

@[expose] public section

noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Experiment

def economy : Model :=
  ⟨1 / 2, 3 / 4, 1 / 2, 1 / 3, 1 / 3, Return.H, Return.E, Historical.G⟩

def town : State := ⟨1 / 209, 53 / 52, 18, 41 / 100⟩

theorem regular : economy.Regular := by
  refine ⟨by norm_num [economy], by norm_num [economy],
    by norm_num [economy], by norm_num [economy], by norm_num [economy],
    by norm_num [economy], by norm_num [economy],
    fun _ _ he hg => Return.hpos he hg, fun _ _ => le_max_left _ _, ?_⟩
  intro e L he hL
  change 0 ≤ Historical.G e L
  unfold Historical.G
  positivity

theorem income_sq {s : State} (he : 0 ≤ s.e) (hg : 0 ≤ s.g) (hx : 0 < s.x) :
    0 < z economy s ∧ (z economy s) ^ 2 = Return.H s.e s.g * s.x :=
  Historical.income_sq he hg hx

theorem town_income : z economy town = 3 := by
  obtain ⟨hp, hs⟩ := income_sq (s := town) (by norm_num [town])
    (by norm_num [town]) (by norm_num [town])
  have hh : Return.H town.e town.g * town.x = 9 := by
    norm_num [Return.H, town]
  rw [hh] at hs
  nlinarith

/-- Initial adults inherited the schooling prescribed by their growth rate. -/
theorem town_education : town.e = economy.E town.g := by
  norm_num [town, economy, Return.E]

theorem town_above : AboveBoth economy town := by
  have hv : viable economy town := by
    unfold viable
    rw [town_income]
    norm_num [town, economy]
  refine ⟨hv, by norm_num [town], ?_⟩
  rw [consumption_formula regular hv, town_income]
  norm_num [economy]

/-- Global schooling demand for every nonnegative technology growth rate. -/
theorem optimal_school {g : ℝ} (hg : 0 ≤ g) :
    economy.family.EducationDemand (fun e => economy.h e g) (economy.E g) := by
  refine ⟨le_max_left _ _, ?_⟩
  intro a ha
  have hc (v e : ℝ) :
      v / Parent.childCost economy.family.q economy.family.u e =
        3 * (v / (1 + e)) := by
    change v / (1 / 3 + 1 / 3 * e) = _
    rw [show (1 : ℝ) / 3 + 1 / 3 * e = (1 + e) / 3 by ring,
      div_div_eq_mul_div]
    ring
  rw [hc, hc]
  exact mul_le_mul_of_nonneg_left (Parent.schooling_global_optimum ha hg) (by norm_num)

/-- The schooling cutoff is exactly one on the nonnegative growth domain. -/
theorem school_cutoff : SchoolCutoff economy 1 := by
  intro g hg
  exact Parent.schooling_zero_iff hg

/-- A4 at the initial population, using the greatest nonnegative schooling root. -/
theorem greatest_high_root_A4 :
    ∃ eH : ℝ, 3 / 4 < eH ∧ economy.E (economy.innov eH town.L) = eH ∧
      (∀ e : ℝ, 0 ≤ e → economy.E (economy.innov e town.L) = e → e ≤ eH) ∧
      (1 : ℝ) < economy.γ / economy.q - 1 ∧
        economy.γ / economy.q - 1 < economy.innov eH town.L := by
  obtain ⟨eH, heH, hfix, hgreat, _, hhigh⟩ := Historical.greatest_high_root_A4
  refine ⟨eH, heH, hfix, hgreat, by norm_num [economy], ?_⟩
  change (3 / 4 : ℝ) / (1 / 3) - 1 < Historical.G eH (41 / 100)
  change (3 / 4 : ℝ) / (453 / 10000) - 1 < Historical.G eH (41 / 100) at hhigh
  norm_num at hhigh ⊢
  linarith

end MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Experiment
end
