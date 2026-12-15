/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.EcologicalGrowth
public import MathEconLibExamples.Macroeconomics.GalorWeil.EcologyEconomy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Exact ecological stress cases

These synthetic cases share the same initial household economy and resource stock.
The machine-free case returns to the Malthusian corner in one generation and
exhausts the resource stock in two. With machines, a sufficiently large compute
footprint instead makes the next generation nonviable while its stock is positive.
The conclusions are exact implications of the stated extension, not empirical
claims about AI or historical economies.
-/

@[expose] public section
noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Experiment

def society (machines : ℝ) : World := ⟨town, 369 / 25, machines, 1 / 2⟩

def policy (cap : ℝ) : Scenario :=
  ⟨1, 125 / 82, 1, 3321 / 50, 1 / 4, fun I => min cap (I / 5)⟩

def equipped : World := society (3321 / 25)

theorem consistent (M : ℝ) :
    (society M).s.x * (society M).s.L = (society M).A * (society M).R := by
  norm_num [society, town]

theorem initial_income (M : ℝ) : z economy (society M).s = 3 := town_income

theorem initial_viable (M : ℝ) : viable economy (society M).s := town_above.1

theorem flow_equipped (cap : ℝ) : flow (policy cap) equipped = 81 / 16 := by
  norm_num [flow, policy, equipped, society, autonomous, activation]

theorem flow_no_ai (cap : ℝ) : flow (policy cap) (society 0) = 0 := by
  norm_num [flow, policy, society, autonomous, activation]

private theorem no_ai_engine (cap : ℝ) : engine economy (policy cap) (society 0) = economy := by
  simp [engine, flow_no_ai]

/-- At date zero the machine-free parents optimally choose zero schooling. -/
theorem no_ai_school : school (engine economy (policy (1 / 10)) (society 0))
    (society 0).s = 0 := by
  rw [no_ai_engine]
  norm_num [school, rate, economy, society, town, Historical.G, Return.E]

/-- The complete first machine-free state, obtained without normalizing real powers. -/
theorem no_ai_first : advance economy (policy (1 / 10)) (society 0) =
    ⟨⟨0, 1921 / 3455, 10752 / 3455, 369 / 400⟩, 1983744 / 86375, 0, 1 / 8⟩ := by
  have hg : rate economy town = 1921 / 3455 := by
    norm_num [rate, economy, town, Historical.G]
  have hs : school economy town = 0 := by
    rw [school, hg]
    norm_num [economy, Return.E]
  have hn : births economy town = 9 / 4 := by
    rw [births, town_income, hs]
    norm_num [time, cost, economy]
  have hb : burden (policy (1 / 10)) (society 0) = 5 / 8 := by
    unfold burden
    rw [flow_no_ai]
    norm_num [pressure, policy, society, town]
  simp only [advance, resourceStep, step, gross, no_ai_engine, hb]
  simp only [show (society 0).s = town from rfl, hg, hs, hn]
  norm_num [society, policy, stockNext, renewal, town]

theorem no_ai_stock_one : (advance economy (policy (1 / 10)) (society 0)).R = 1 / 8 := by
  rw [no_ai_first]

/-- The first generation is viable, consumes at subsistence, and chooses no schooling. -/
theorem no_ai_corner : AtMalthusianCorner economy
    (advance economy (policy (1 / 10)) (society 0)).s := by
  rw [no_ai_first]
  let s : State := ⟨0, 1921 / 3455, 10752 / 3455, 369 / 400⟩
  change AtMalthusianCorner economy s
  obtain ⟨hp, hs⟩ := income_sq (s := s) (by norm_num [s])
    (by norm_num [s]) (by norm_num [s])
  have hsq : (z economy s) ^ 2 = 10752 / 6143 := by
    norm_num [s, Return.H] at hs
    exact hs
  have hlo : (1 / 2 : ℝ) < z economy s := by nlinarith
  have hhi : z economy s ≤ 2 := by nlinarith
  have hv : viable economy s := by
    refine ⟨by norm_num [s], by norm_num [s], by norm_num [s], by norm_num [s], ?_⟩
    exact hlo
  refine ⟨hv, rfl, ?_, ?_⟩
  · apply consumption_at_floor regular hv
    norm_num [frontier, economy]
    exact hhi
  · norm_num [school, rate, economy, s, Historical.G, Return.E]

/-- Exhaustion occurs at date two, following the viable date-one corner. -/
theorem no_ai_exhausted : (run economy (policy (1 / 10)) (society 0) 2).R = 0 := by
  change (advance economy (policy (1 / 10))
    (advance economy (policy (1 / 10)) (society 0))).R = 0
  rw [no_ai_first]
  norm_num [advance, burden, flow, autonomous, activation, policy, pressure, stockNext, renewal]

/-- Initial augmented innovation does not depend on the compute cap. -/
theorem equipped_rate (cap : ℝ) :
    rate (engine economy (policy cap) equipped) equipped.s = 310591 / 55280 := by
  change Historical.G town.e town.L + flow (policy cap) equipped = _
  rw [flow_equipped]
  norm_num [Historical.G, town]

theorem equipped_school (cap : ℝ) :
    school (engine economy (policy cap) equipped) equipped.s = 255311 / 476431 := by
  unfold school
  rw [equipped_rate]
  norm_num [engine, economy, Return.E]

theorem equipped_births (cap : ℝ) :
    births (engine economy (policy cap) equipped) equipped.s = 1429293 / 975656 := by
  have hz : z (engine economy (policy cap) equipped) equipped.s = 3 := town_income
  rw [births, hz, equipped_school]
  norm_num [time, cost, engine, economy]

/-- A cap of 0.646 leaves a small positive environmental stock after one generation. -/
theorem high_cap_stock : (advance economy (policy (323 / 500)) equipped).R = 11 / 12125 := by
  change stockNext (policy (323 / 500)).r equipped.R
    (burden (policy (323 / 500)) equipped) = _
  unfold burden
  rw [flow_equipped]
  norm_num [pressure, policy, equipped, society, town, stockNext, renewal]

private theorem high_cap_state : (advance economy (policy (323 / 500)) equipped).s =
    ⟨255311 / 476431, 310591 / 55280, 2944954950102 / 19958587898125,
      58601013 / 97565600⟩ := by
  have hr : stockNext (policy (323 / 500)).r equipped.R
      (burden (policy (323 / 500)) equipped) = 11 / 12125 := high_cap_stock
  simp only [advance, resourceStep, step, equipped_rate, equipped_school, equipped_births, hr]
  norm_num [equipped, society, town]

/-- Positive remaining stock does not ensure that income covers subsistence. -/
theorem high_cap_nonviable :
    0 < (advance economy (policy (323 / 500)) equipped).R ∧
      ¬ viable economy (advance economy (policy (323 / 500)) equipped).s := by
  constructor
  · rw [high_cap_stock]
    norm_num
  · rw [high_cap_state]
    let s : State := ⟨255311 / 476431, 310591 / 55280,
      2944954950102 / 19958587898125, 58601013 / 97565600⟩
    change ¬ viable economy s
    obtain ⟨hp, hs⟩ := income_sq (s := s) (by norm_num [s])
      (by norm_num [s]) (by norm_num [s])
    have hsq : (z economy s) ^ 2 = 1472477475051 / 19958587898125 := by
      norm_num [s, Return.H] at hs
      exact hs
    intro hv
    have hlo : (1 / 2 : ℝ) < z economy s := hv.2.2.2.2
    nlinarith

end MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Experiment
end
