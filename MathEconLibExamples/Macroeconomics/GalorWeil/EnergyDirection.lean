/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.EnergyProjects
public import MathEconLibExamples.Macroeconomics.GalorWeil.EnergyInvestment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A sharp threshold for the direction of energy research

AI research services raise solar research productivity up to a cap. The exact
threshold compares optimized private project payoffs in the hypothetical town.
It is conditional on the stipulated productivity response and project menu.
-/

@[expose] public section
noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Energy.Town

theorem solar_cost (a : ℝ) : cost market (solar a) = 13 / (16 * a) + 3 / 16 := by
  unfold cost market solar
  ring

theorem solar_effort {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    effort market (solar a) = 8 * a / (13 + 3 * a) := by
  have hd : 0 < 13 + 3 * a := by linarith
  have hratio : (solar a).pass * prize market (solar a) / cost market (solar a) =
      8 * a / (13 + 3 * a) := by
    rw [solar_prize, solar_cost]
    simp only [solar]
    field_simp
    ring
  have hpos : 0 < 8 * a / (13 + 3 * a) := div_pos (by linarith) hd
  have hlt : 8 * a / (13 + 3 * a) < 1 :=
    (div_lt_iff₀ hd).mpr (by linarith)
  unfold effort choose
  rw [hratio, min_eq_right hlt.le, max_eq_right hpos.le]

theorem solar_score {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    score market (solar a) = 2 * a / (13 + 3 * a) := by
  rw [score, solar_prize, solar_cost, solar_effort ha ha1]
  unfold reward solar
  field_simp
  ring

/-- AI services improve research productivity up to the normalized frontier. -/
def solarProductivity (I : ℝ) := min 1 (13 / 29 * (1 + I))

theorem solarProductivity_pos {I : ℝ} (hI : 0 ≤ I) : 0 < solarProductivity I := by
  unfold solarProductivity
  apply lt_min zero_lt_one
  nlinarith

theorem solarProductivity_le_one (I : ℝ) : solarProductivity I ≤ 1 :=
  min_le_left _ _

theorem solarProductivity_zero : solarProductivity 0 = 13 / 29 := by
  norm_num [solarProductivity]

theorem solarProductivity_full : solarProductivity (16 / 13) = 1 := by
  norm_num [solarProductivity]

theorem solar_score_gt_iff {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    score market nuclear < score market (solar a) ↔ 117 / 229 < a := by
  rw [nuclear_score, solar_score ha ha1, lt_div_iff₀ (by linarith : 0 < 13 + 3 * a)]
  constructor <;> intro h <;> linarith

theorem solar_score_lt_iff {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    score market (solar a) < score market nuclear ↔ a < 117 / 229 := by
  rw [nuclear_score, solar_score ha ha1, div_lt_iff₀ (by linarith : 0 < 13 + 3 * a)]
  constructor <;> intro h <;> linarith

theorem direction_solar_iff {I : ℝ} (hI : 0 ≤ I) :
    score market nuclear < score market (solar (solarProductivity I)) ↔ 32 / 229 < I := by
  rw [solar_score_gt_iff (solarProductivity_pos hI) (solarProductivity_le_one I)]
  unfold solarProductivity
  rw [lt_min_iff]
  norm_num
  constructor <;> intro h <;> linarith

theorem direction_nuclear_iff {I : ℝ} (hI : 0 ≤ I) :
    score market (solar (solarProductivity I)) < score market nuclear ↔ I < 32 / 229 := by
  rw [solar_score_lt_iff (solarProductivity_pos hI) (solarProductivity_le_one I)]
  unfold solarProductivity
  rw [min_lt_iff]
  norm_num
  constructor <;> intro h <;> linarith

theorem direction_tie :
    score market (solar (solarProductivity (32 / 229))) = score market nuclear := by
  rw [solar_score (solarProductivity_pos (by norm_num)) (solarProductivity_le_one _),
    nuclear_score]
  norm_num [solarProductivity]

theorem direction_tie_iff {I : ℝ} (hI : 0 ≤ I) :
    score market (solar (solarProductivity I)) = score market nuclear ↔ I = 32 / 229 := by
  constructor
  · intro h
    have hlow : ¬ I < 32 / 229 := by
      intro hlt
      have := (direction_nuclear_iff hI).mpr hlt
      linarith
    have hhigh : ¬ 32 / 229 < I := by
      intro hlt
      have := (direction_solar_iff hI).mpr hlt
      linarith
    exact le_antisymm (le_of_not_gt hhigh) (le_of_not_gt hlow)
  · rintro rfl
    exact direction_tie

end MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Energy.Town
end
