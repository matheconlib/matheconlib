/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.EnergyResearch
public import MathEconLibExamples.Macroeconomics.GalorWeil.PostShockRecovery
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact benchmarks for two sponsored energy projects

The solar and nuclear labels denote hypothetical parameter choices. Their
deployment is conditional on qualification; these calculations make no claim
about the qualification or safety of any actual technology.
-/

@[expose] public section
noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Energy.Town

def d : ℝ := Experiment.PostShock.D0
def Δ : ℝ := d - 3/128
def market : Market := ⟨2,1/2,1/2⟩
def solar (a : ℝ) : Project := ⟨1-2*Δ,Δ,1,4/5,13/16,a,1/16⟩
def nuclear : Project := ⟨1-2*Δ,Δ,1,3/5,2/3,1,1/9⟩

theorem solar_admissible {a : ℝ} (ha : 0 < a) : Admissible market (solar a) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,ha,?_⟩ <;>
    norm_num [market,solar,UnitChoice,Δ,d,Experiment.PostShock.D0,Experiment.PostShock.R1]

theorem high_solar_admissible : Admissible market (solar 1) :=
  solar_admissible (by norm_num)

theorem low_solar_admissible : Admissible market (solar (13/29)) :=
  solar_admissible (by norm_num)

theorem nuclear_admissible : Admissible market nuclear := by
  constructor <;>
    norm_num [market,nuclear,UnitChoice,Δ,d,Experiment.PostShock.D0,Experiment.PostShock.R1]

theorem market_horizon : horizon market = 5/4 := by norm_num [horizon,market]

theorem solar_margin (a : ℝ) : margin market (solar a) = 1 := by
  unfold margin market solar
  ring

theorem nuclear_margin : margin market nuclear = 1 := by
  unfold margin market nuclear
  ring

theorem solar_deploy (a : ℝ) : deploy market (solar a) = 1 := by
  rw [deploy,solar_margin]
  norm_num [solar,choose]

theorem nuclear_deploy : deploy market nuclear = 1 := by
  rw [deploy,nuclear_margin]
  norm_num [nuclear,choose]

theorem solar_prize (a : ℝ) : prize market (solar a) = 5/8 := by
  rw [prize,market_horizon,solar_deploy,profit,solar_margin]
  norm_num [reward,solar]

theorem nuclear_prize : prize market nuclear = 5/8 := by
  rw [prize,market_horizon,nuclear_deploy,profit,nuclear_margin]
  norm_num [reward,nuclear]

theorem high_solar_cost : cost market (solar 1) = 1 := by
  norm_num [cost,market,solar]

theorem low_solar_cost : cost market (solar (13/29)) = 2 := by
  norm_num [cost,market,solar]

theorem nuclear_cost : cost market nuclear = 1 := by
  norm_num [cost,market,nuclear]

theorem high_solar_effort : effort market (solar 1) = 1/2 := by
  rw [effort,solar_prize,high_solar_cost]
  norm_num [solar,choose]

theorem low_solar_effort : effort market (solar (13/29)) = 1/4 := by
  rw [effort,solar_prize,low_solar_cost]
  norm_num [solar,choose]

theorem nuclear_effort : effort market nuclear = 3/8 := by
  rw [effort,nuclear_prize,nuclear_cost]
  norm_num [nuclear,choose]

theorem high_solar_score : score market (solar 1) = 1/8 := by
  rw [score,solar_prize,high_solar_cost,high_solar_effort]
  norm_num [reward,solar]

theorem low_solar_score : score market (solar (13/29)) = 1/16 := by
  rw [score,solar_prize,low_solar_cost,low_solar_effort]
  norm_num [reward,solar]

theorem nuclear_score : score market nuclear = 9/128 := by
  rw [score,nuclear_prize,nuclear_cost,nuclear_effort]
  norm_num [reward,nuclear]

theorem strict_reversal : score market (solar (13/29)) < score market nuclear ∧
    score market nuclear < score market (solar 1) := by
  rw [low_solar_score,nuclear_score,high_solar_score]
  norm_num

theorem high_solar_chance : chance market (solar 1) = 2/5 := by
  rw [chance,high_solar_effort]
  norm_num [solar]

theorem nuclear_chance : chance market nuclear = 9/40 := by
  rw [chance,nuclear_effort]
  norm_num [nuclear]

theorem high_solar_success_draw : draw market (solar 1) d true = 1/32 := by
  rw [draw,high_solar_effort,solar_deploy]
  norm_num [computing,solar,Δ]

theorem nuclear_success_draw : draw market nuclear d true = 1/32 := by
  rw [draw,nuclear_effort,nuclear_deploy]
  norm_num [computing,nuclear,Δ]

theorem high_solar_failure_draw : draw market (solar 1) d false = d + 1/128 := by
  rw [draw,high_solar_effort]
  norm_num [computing,solar]

theorem nuclear_failure_draw : draw market nuclear d false = d + 1/128 := by
  rw [draw,nuclear_effort]
  norm_num [computing,nuclear]

theorem high_solar_failure_exhausts :
    (Experiment.PostShock.drawStep (draw market (solar 1) d false)
      Experiment.PostShock.shocked).R = 0 := by
  rw [high_solar_failure_draw]
  norm_num [Experiment.PostShock.drawStep,Experiment.PostShock.shocked,stockNext,
    renewal,d,Experiment.PostShock.D0,Experiment.PostShock.R1]

theorem nuclear_failure_exhausts :
    (Experiment.PostShock.drawStep (draw market nuclear d false)
      Experiment.PostShock.shocked).R = 0 := by
  rw [nuclear_failure_draw]
  norm_num [Experiment.PostShock.drawStep,Experiment.PostShock.shocked,stockNext,
    renewal,d,Experiment.PostShock.D0,Experiment.PostShock.R1]

def zeroPrice : Market := { market with price := 0 }

theorem zero_price_solar_admissible : Admissible zeroPrice (solar 1) := by
  constructor <;>
    norm_num [zeroPrice,market,solar,UnitChoice,Δ,d,
      Experiment.PostShock.D0,Experiment.PostShock.R1]

theorem zero_price_solar_deploy : deploy zeroPrice (solar 1) = 44981/917504 := by
  norm_num [deploy,choose,margin,zeroPrice,market,solar,Δ,d,
    Experiment.PostShock.D0,Experiment.PostShock.R1]

/-- Even qualification and discovery do not rescue the unpriced benchmark. -/
theorem zero_price_solar_success_exhausts :
    (Experiment.PostShock.drawStep (draw zeroPrice (solar 1) d true)
      Experiment.PostShock.shocked).R = 0 := by
  have hc : 0 ≤ computing (solar 1) (effort zeroPrice (solar 1)) := by
    change 0 ≤ (1/16:ℝ) * effort zeroPrice (solar 1) ^ 2 / 2
    exact div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by norm_num)
  have hb : Experiment.PostShock.shocked.R + renewal 1 Experiment.PostShock.shocked.R ≤
      d - Δ * (44981/917504) := by
    norm_num [Δ,d,Experiment.PostShock.D0,Experiment.PostShock.R1,
      Experiment.PostShock.shocked,renewal]
  have hd : Experiment.PostShock.shocked.R + renewal 1 Experiment.PostShock.shocked.R ≤
      draw zeroPrice (solar 1) d true := by
    rw [draw,zero_price_solar_deploy]
    change Experiment.PostShock.shocked.R + renewal 1 Experiment.PostShock.shocked.R ≤
      d + computing (solar 1) (effort zeroPrice (solar 1)) - Δ * (44981/917504)
    linarith
  change max 0 (Experiment.PostShock.shocked.R +
    renewal 1 Experiment.PostShock.shocked.R - draw zeroPrice (solar 1) d true) = 0
  exact max_eq_left (sub_nonpos.mpr hd)

end MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Energy.Town
end
