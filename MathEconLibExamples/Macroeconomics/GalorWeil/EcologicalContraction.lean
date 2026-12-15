/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.EcologicalStress
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Population contraction with viable households

A temporary resource withdrawal reduces household income near subsistence.
The resulting low fertility brings the second successor population below the
initial population. Both successor generations remain viable. Withdrawing only
renewal after the initial shock keeps the remaining positive stock constant.
This synthetic finite-horizon example establishes population contraction,
without implying extinction or a long-run recovery path.
-/

@[expose] public section
noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Experiment

def withdrawalState : State := resourceStep economy town 1 (1 / 2) (35 / 48)

def contractionState : State := step economy withdrawalState

theorem withdrawal_stock : stockNext 1 (1 / 2) (35 / 48) = 1 / 48 := by
  norm_num [stockNext, renewal]

theorem withdrawal_coordinates :
    withdrawalState = ⟨0, 1921 / 3455, 1792 / 3455, 369 / 400⟩ := by
  have hg : rate economy town = 1921 / 3455 := by
    norm_num [rate, economy, town, Historical.G]
  have hs : school economy town = 0 := by
    rw [school, hg]
    norm_num [economy, Return.E]
  have hn : births economy town = 9 / 4 := by
    rw [births, town_income, hs]
    norm_num [time, cost, economy]
  simp only [withdrawalState, resourceStep, step, hg, hs, hn, withdrawal_stock]
  norm_num [town]

theorem withdrawal_income :
    0 < z economy withdrawalState ∧ (z economy withdrawalState) ^ 2 = 1792 / 6143 := by
  rw [withdrawal_coordinates]
  obtain ⟨hp, hs⟩ := income_sq (s := ⟨0, 1921 / 3455, 1792 / 3455, 369 / 400⟩)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hp, ?_⟩
  norm_num [Return.H] at hs
  exact hs

/-- Low income binds consumption and leaves both generations' schooling at zero. -/
theorem withdrawal_corner : AtMalthusianCorner economy withdrawalState := by
  obtain ⟨hp, hs⟩ := withdrawal_income
  have hlo : (1 / 2 : ℝ) < z economy withdrawalState := by nlinarith
  have hhi : z economy withdrawalState ≤ 2 := by nlinarith
  have hv : viable economy withdrawalState := by
    refine ⟨?_, ?_, ?_, ?_, hlo⟩ <;> rw [withdrawal_coordinates] <;> norm_num
  refine ⟨hv, ?_, consumption_at_floor regular hv ?_, ?_⟩
  · rw [withdrawal_coordinates]
  · norm_num [frontier, economy]
    exact hhi
  · rw [withdrawal_coordinates]
    norm_num [school, rate, economy, Historical.G, Return.E]

/-- Fertility is positive but small enough to reverse the preceding population increase. -/
theorem withdrawal_births :
    0 < births economy withdrawalState ∧ births economy withdrawalState < 4 / 9 := by
  obtain ⟨hp, hs⟩ := withdrawal_income
  have hz : z economy withdrawalState < 9 / 16 := by nlinarith
  have hdiv : (8 / 9 : ℝ) < (1 / 2) / z economy withdrawalState := by
    apply (lt_div_iff₀ hp).mpr
    linarith
  have hn : births economy withdrawalState =
      3 * min (3 / 4) (1 - (1 / 2) / z economy withdrawalState) := by
    rw [births, withdrawal_corner.2.2.2]
    norm_num [cost, time, economy]
    ring
  have hbound : births economy withdrawalState ≤
      3 * (1 - (1 / 2) / z economy withdrawalState) := by
    rw [hn]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
  exact ⟨(positive regular withdrawal_corner.1).2.2.1, by linarith⟩

/-- Removing only renewal maintains the remaining stock and gives the ordinary step. -/
theorem renewal_only_step :
    stockNext 1 (1 / 48) (renewal 1 (1 / 48)) = 1 / 48 ∧
      resourceStep economy withdrawalState 1 (1 / 48) (renewal 1 (1 / 48)) = contractionState := by
  have hr : stockNext 1 (1 / 48) (renewal 1 (1 / 48)) = 1 / 48 := by
    norm_num [stockNext, renewal]
  refine ⟨hr, ?_⟩
  simp only [resourceStep, hr, contractionState]
  norm_num

/-- Falling population raises resources per adult enough to preserve viability. -/
theorem contraction_viable : viable economy contractionState := by
  have hv := withdrawal_corner.1
  obtain ⟨hn, hnlt⟩ := withdrawal_births
  have hg : 0 ≤ rate economy withdrawalState :=
    regular.2.2.2.2.2.2.2.2.2 _ _ hv.1 hv.2.2.2.1
  have hratio : 1 < (1 + rate economy withdrawalState) / births economy withdrawalState := by
    apply (lt_div_iff₀ hn).mpr
    linarith
  have hxgrow : withdrawalState.x < contractionState.x := by
    change withdrawalState.x <
      (1 + rate economy withdrawalState) / births economy withdrawalState * withdrawalState.x
    nlinarith [mul_pos (sub_pos.mpr hratio) hv.2.2.1]
  have hxhalf : (1 / 2 : ℝ) < withdrawalState.x := by
    rw [withdrawal_coordinates]
    norm_num
  have hx : 0 < contractionState.x := hv.2.2.1.trans hxgrow
  have he : 0 ≤ contractionState.e := by
    change 0 ≤ economy.E (rate economy withdrawalState)
    exact regular.2.2.2.2.2.2.2.2.1 _ hg
  have hg' : 0 ≤ contractionState.g := hg
  have hh : (1 / 2 : ℝ) ≤ Return.H contractionState.e contractionState.g :=
    Return.human_capital_choice_floor hg
  obtain ⟨hz, hzsq⟩ := income_sq he hg' hx
  refine ⟨he, hg', hx, mul_pos hn hv.2.2.2.1, ?_⟩
  change (1 / 2 : ℝ) < z economy contractionState
  nlinarith [mul_nonneg (sub_nonneg.mpr hh) hx.le]

/-- Both successor generations survive while population falls below its initial level. -/
theorem viable_population_contraction :
    AtMalthusianCorner economy withdrawalState ∧ viable economy contractionState ∧
      0 < contractionState.L ∧ contractionState.L < town.L ∧ town.L < withdrawalState.L := by
  obtain ⟨hn, hnlt⟩ := withdrawal_births
  have hL : withdrawalState.L = 369 / 400 := by rw [withdrawal_coordinates]
  refine ⟨withdrawal_corner, contraction_viable, contraction_viable.2.2.2.1, ?_, ?_⟩
  · change births economy withdrawalState * withdrawalState.L < town.L
    rw [hL]
    norm_num [town]
    linarith
  · rw [hL]
    norm_num [town]

end MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Experiment
end
