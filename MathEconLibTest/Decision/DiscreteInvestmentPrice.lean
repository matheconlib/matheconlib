/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLibExamples.AssetPricing.DiscreteInvestmentPrice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Exact price-cliff and stable-menu controls -/

@[expose] public noncomputable section

open MathEconLib.Probability NNReal
open MathEconLib.DynamicProgramming.StochasticBellman
open MathEconLibExamples.InvestmentPrice
open MathEconLibExamples.InvestmentPrice.PurchaseBudget

namespace MathEconLibTest.DiscreteInvestmentPrice

/-- States have current wealth zero, one, or four. -/
def wealth (s : Fin 3) : ℝ := if s = 0 then 0 else if s = 1 then 1 else 4

/-- Either buy one unit of an investment or consume all wealth. -/
def units (_ : Fin 3) (a : Bool) : ℝ := if a then 1 else 0

/-- All base actions are available before the cash constraint is imposed. -/
def budget : PurchaseBudget (Fin 3) Bool where
  wealth := wealth
  units := units
  base := fun _ ↦ Finset.univ
  wealth_nonneg s := by fin_cases s <;> norm_num [wealth]
  units_nonneg _ a := by cases a <;> norm_num [units]
  zero_available s := ⟨false, Finset.mem_univ _, rfl⟩

/-- Linear current-consumption utility. -/
def utility (_ : Fin 3) (c : ℝ) : ℝ := c

/-- Consumption uses all uninvested cash. The one-unit investment pays four
at the next date, independently of its purchase quote. -/
def returns (_ : Fin 3) (a : Bool) : FinDist (Fin 3) :=
  FinDist.pure (if a then 2 else 0)

def half : ℝ≥0 := ⟨1 / 2, by norm_num⟩

/-- A native finite model with a constant purchase quote. -/
def market (p : ℝ) : Model (Fin 3) Bool :=
  budget.quotedModel utility returns (fun _ ↦ p)

/-- The purchase is feasible at initial wealth one precisely up to quote one. -/
theorem investment_feasible (p : ℝ) :
    true ∈ (market p).menu 1 ↔ p ≤ 1 := by
  change true ∈ budget.affordable (fun _ ↦ p) 1 ↔ _
  rw [mem_affordable]
  norm_num [budget, units, wealth]

/-- The zero-quantity option always remains feasible. -/
theorem consumption_feasible (p : ℝ) : false ∈ (market p).menu 1 := by
  change false ∈ budget.affordable (fun _ ↦ p) 1
  rw [mem_affordable]
  norm_num [budget, units, wealth]

/-- Current consumption and terminal liquidation determine each one-step score. -/
theorem consumption_score (p : ℝ) : score (market p) half wealth 1 false = 1 := by
  norm_num [market, quotedModel, budget, score, utility, wealth, units, returns,
    half, FinDist.expect_pure]

theorem investment_score (p : ℝ) : score (market p) half wealth 1 true = 3 - p := by
  norm_num [market, quotedModel, budget, score, utility, wealth, units, returns,
    half, FinDist.expect_pure]
  change 1 - p + (1 / 2 : ℝ) * 4 = 3 - p
  ring

/-- An affordable purchase is optimal in the example, with exact price sensitivity. -/
theorem value_before_cliff (p : ℝ) (hp : p ≤ 1) :
    bellman (market p) half wealth 1 = 3 - p := by
  apply le_antisymm
  · obtain ⟨a, _, he⟩ := attained (market p) half wealth 1
    rw [he]
    cases a
    · rw [consumption_score]
      linarith
    · rw [investment_score]
  · rw [← investment_score p]
    exact score_le_bellman (market p) half wealth 1 ((investment_feasible p).mpr hp)

/-- Any increase above the cash constraint deletes the investment and leaves
consumption as the only feasible action. -/
theorem value_after_cliff (p : ℝ) (hp : 1 < p) :
    bellman (market p) half wealth 1 = 1 := by
  apply le_antisymm
  · obtain ⟨a, ha, he⟩ := attained (market p) half wealth 1
    rw [he]
    cases a
    · rw [consumption_score]
    · exact False.elim ((not_le_of_gt hp) ((investment_feasible p).mp ha))
  · rw [← consumption_score p]
    exact score_le_bellman (market p) half wealth 1 (consumption_feasible p)

/-- An arbitrarily small price perturbation changes the attainable value by one
whole unit, despite identical return rows and continuous linear rewards. -/
theorem cliff_jump (ε : ℝ) (hε : 0 < ε) :
    bellman (market 1) half wealth 1 - bellman (market (1 + ε)) half wealth 1 = 1 := by
  rw [value_before_cliff 1 le_rfl, value_after_cliff _ (by linarith)]
  norm_num

/-- With stable menus the one-period tariff is attained: a price increase of
one quarter lowers the optimum by exactly a quarter. -/
theorem stable_tariff_attains :
    bellman (market (1 / 2)) half wealth 1 - bellman (market (3 / 4)) half wealth 1 =
      1 / 4 := by
  rw [value_before_cliff _ (by norm_num), value_before_cliff _ (by norm_num)]
  norm_num

/-- Prices 1/2 and 3/4 have identical affordable menus at all three states. -/
theorem stable_fixture :
    budget.affordable (fun _ ↦ 1 / 2) = budget.affordable (fun _ ↦ 3 / 4) := by
  funext s
  ext a
  fin_cases s <;> cases a <;>
    norm_num [mem_affordable, budget, wealth, units]

/-- The general native horizon error bound has the exact sharp value here. -/
theorem stable_tariff_certificate :
    bellman (market (1 / 2)) half wealth 1 - bellman (market (3 / 4)) half wealth 1 ≤
      1 / 4 := by
  have h := budget.horizon_stable_price_error utility returns half
    (fun _ ↦ 1 / 2) (fun _ ↦ 3 / 4) (by intro s; norm_num) stable_fixture
    (L := 1) (Q := 1) (ε := 1 / 4) (by norm_num) (by norm_num)
    (by intro s a _; cases a <;> norm_num [budget, units])
    (by intro s; norm_num)
    (by intro s x y; simp [utility]) wealth 1 1
  simpa [market] using h

/-- Transition laws remain identical, irrespective of price changes. -/
theorem rows_price_independent (p q : ℝ) :
    (market p).row = (market q).row := rfl

/-- Every immediate reward changes by at most the quote change; the cliff in
optimal value is not a discontinuity of the reward function. -/
theorem rewards_lipschitz (p q : ℝ) (s : Fin 3) (a : Bool) :
    |(market p).reward s a - (market q).reward s a| ≤ |p-q| := by
  cases a
  · simp [market, quotedModel, budget, utility, units]
  · change |(wealth s - p * 1) - (wealth s - q * 1)| ≤ |p-q|
    have he : wealth s - p * 1 - (wealth s - q * 1) = -(p-q) := by ring
    rw [he, abs_neg]

end MathEconLibTest.DiscreteInvestmentPrice

end
