/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module
public import MathEconLibExamples.Macroeconomics.GalorWeil.TraditionalConservation
public import MathEconLibExamples.Macroeconomics.GalorWeil.EcologicalStress
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Recovery after a resource shock without machines

The withdrawal schedule is an exogenous intervention, not an optimizing policy.
The wrapper uses the original household choices and explicit resource accounting.
After two reduced withdrawals, the existing human conservation rule applies.
-/
@[expose] public section
noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Experiment.PostShock

/-- Machine-free transition with aggregate withdrawal D and regeneration r=1. -/
def drawStep (D : ℝ) (w : World) : World :=
  ⟨resourceStep economy w.s 1 w.R D,
    (1 + rate economy w.s) * w.A, 0, stockNext 1 w.R D⟩

def R1 : ℝ := 460725 / 1835008
def D0 : ℝ := 3/4 - R1
def R2 : ℝ := R1 + renewal 1 R1 - 1/32
def R3 : ℝ := R2 + renewal 1 R2 - 1/32

def shocked : World :=
  ⟨⟨0,1921/3455,(86016/3455)*R1,369/400⟩,1983744/86375,0,R1⟩
def repaired : World :=
  ⟨⟨0,2214/2969,(10281745152/256447375)*R2/(4059/2000),4059/2000⟩,
    10281745152/256447375,0,R2⟩
def recovered : World :=
  ⟨⟨7295/75531,24354/17059,
    (60828273139968/624962252875)*R3/(2759222961/662608000),2759222961/662608000⟩,
    60828273139968/624962252875,0,R3⟩

theorem shock_stock_choice : R1 = (15/8:ℝ)^2 * 6143/86016 ∧ 0 < D0 := by
  norm_num [R1,D0]

theorem first_step : drawStep D0 (society 0) = shocked := by
  have hg : rate economy town = 1921/3455 := by
    norm_num [rate,economy,town,Historical.G]
  have hs : school economy town = 0 := by
    rw [school,hg]; norm_num [economy,Return.E]
  have hn : births economy town = 9/4 := by
    rw [births,town_income,hs]; norm_num [time,cost,economy]
  simp only [drawStep,resourceStep,step,show (society 0).s = town from rfl,hg,hs,hn]
  norm_num [society,shocked,stockNext,renewal,town,D0,R1]

theorem shocked_income : z economy shocked.s = 15/8 := by
  obtain ⟨hp,hs⟩ := income_sq (s:=shocked.s) (by norm_num [shocked])
    (by norm_num [shocked]) (by norm_num [shocked,R1])
  have hh : Return.H shocked.s.e shocked.s.g * shocked.s.x = (15/8:ℝ)^2 := by
    norm_num [Return.H,shocked,R1]
  rw [hh] at hs
  nlinarith

theorem shocked_births : births economy shocked.s = 11/5 := by
  rw [births,shocked_income]
  norm_num [school,rate,cost,time,economy,shocked,Historical.G,Return.E]

theorem entered_corner : AtMalthusianCorner economy shocked.s := by
  have hv : viable economy shocked.s := by
    unfold viable
    rw [shocked_income]
    norm_num [shocked,R1,economy]
  refine ⟨hv,rfl,consumption_at_floor regular hv ?_,?_⟩
  · rw [shocked_income]; norm_num [frontier,economy]
  · norm_num [school,rate,economy,shocked,Historical.G,Return.E]

/-- Repeating the original aggregate withdrawal immediately exhausts the stock. -/
theorem inaction_exhausts : (drawStep D0 shocked).R = 0 := by
  norm_num [drawStep,shocked,stockNext,renewal,D0,R1]

theorem second_step : drawStep (1/32) shocked = repaired := by
  have hg : rate economy shocked.s = 2214/2969 := by
    norm_num [rate,economy,shocked,Historical.G]
  have hs : school economy shocked.s = 0 := by
    rw [school,hg]; norm_num [economy,Return.E]
  simp only [drawStep,resourceStep,step,hg,hs,shocked_births]
  norm_num [shocked,repaired,stockNext,renewal,R1,R2]

theorem repaired_income : 2 < z economy repaired.s := by
  obtain ⟨hp,hs⟩ := income_sq (s:=repaired.s) (by norm_num [repaired])
    (by norm_num [repaired]) (by norm_num [repaired,R2,R1,renewal])
  have hh : 4 < Return.H repaired.s.e repaired.s.g * repaired.s.x := by
    norm_num [Return.H,repaired,R2,R1,renewal]
  nlinarith

theorem repaired_properties : viable economy repaired.s ∧ repaired.s.e = 0 ∧
    2 < z economy repaired.s := by
  refine ⟨⟨by norm_num [repaired],by norm_num [repaired],
    by norm_num [repaired,R2,R1,renewal],by norm_num [repaired],?_⟩,rfl,repaired_income⟩
  change (1/2:ℝ) < z economy repaired.s
  linarith [repaired_income]

theorem repaired_births : births economy repaired.s = 679779/331304 := by
  have ht : time economy (z economy repaired.s) = 3/4 := by
    apply time_eq_high regular (by linarith [repaired_income])
    norm_num [frontier,economy]
    exact repaired_income.le
  rw [births,ht]
  norm_num [school,rate,cost,economy,repaired,Historical.G,Return.E]

theorem third_step : drawStep (1/32) repaired = recovered := by
  have hg : rate economy repaired.s = 24354/17059 := by
    norm_num [rate,economy,repaired,Historical.G]
  have hs : school economy repaired.s = 7295/75531 := by
    rw [school,hg]; norm_num [economy,Return.E]
  simp only [drawStep,resourceStep,step,hg,hs,repaired_births]
  norm_num [repaired,recovered,stockNext,renewal,R1,R2,R3]

theorem recovered_reserve : HumanReserve recovered := by
  have he : 0 ≤ recovered.s.e := by norm_num [recovered]
  have hg : 0 ≤ recovered.s.g := by norm_num [recovered]
  have hx : 0 < recovered.s.x := by norm_num [recovered,R3,R2,R1,renewal]
  obtain ⟨hp,hs⟩ := income_sq he hg hx
  have hh : 4 < Return.H recovered.s.e recovered.s.g * recovered.s.x := by
    norm_num [Return.H,recovered,R3,R2,R1,renewal]
  have hi : 2 < z economy recovered.s := by nlinarith
  refine ⟨⟨rfl,?_,?_,?_,?_,?_,⟨he,hg,hx,?_,?_⟩,hi⟩,?_⟩ <;>
    first | (change (1/2:ℝ) < z economy recovered.s; linarith) |
      norm_num [recovered,R3,R2,R1,renewal]

theorem recovered_above : AboveBoth economy recovered.s := by
  refine ⟨recovered_reserve.alive,by norm_num [recovered],?_⟩
  rw [consumption_formula regular recovered_reserve.alive]
  apply lt_of_lt_of_le _ (le_max_right _ _)
  change (1/2:ℝ) < (1-3/4)*z economy recovered.s
  linarith [recovered_reserve.income]

/-- Dates 1 and 2 reduce aggregate withdrawal; from date 3 onward human
knowledge reduces per-person pressure under the established conservation rule. -/
def recoveryPath : ℕ → World
  | 0 => society 0
  | 1 => shocked
  | 2 => repaired
  | t+3 => humanPath recovered t

theorem recovery_forever (t : ℕ) :
    1/2 ≤ (recoveryPath (t+3)).R ∧ AboveBoth economy (recoveryPath (t+3)).s := by
  cases t with
  | zero => exact ⟨recovered_reserve.stock,recovered_above⟩
  | succ t => exact human_escape recovered_reserve t

theorem conservation_tail (t : ℕ) :
    recoveryPath (t+4) = protect (recoveryPath (t+3)) :=
  humanPath_succ recovered t

theorem all_viable (t : ℕ) : viable economy (recoveryPath t).s := by
  match t with
  | 0 => exact town_above.1
  | 1 => exact entered_corner.1
  | 2 => exact repaired_properties.1
  | t+3 => exact (human_reserve_all recovered_reserve t).alive

theorem no_machines (t : ℕ) : (recoveryPath t).M = 0 := by
  match t with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | t+3 => exact (human_reserve_all recovered_reserve t).machines

/-- Genuine recovery after entering the household corner; the continuation
without reducing withdrawal instead exhausts immediately after that entry. -/
theorem shock_return_recovery :
    AboveBoth economy (recoveryPath 0).s ∧
    drawStep D0 (recoveryPath 0) = recoveryPath 1 ∧
    AtMalthusianCorner economy (recoveryPath 1).s ∧
    (drawStep D0 (recoveryPath 1)).R = 0 ∧
    drawStep (1/32) (recoveryPath 1) = recoveryPath 2 ∧
    drawStep (1/32) (recoveryPath 2) = recoveryPath 3 ∧
    (∀ t, (recoveryPath t).M = 0) ∧
    (∀ t, 1/2 ≤ (recoveryPath (t+3)).R ∧ AboveBoth economy (recoveryPath (t+3)).s) :=
  ⟨town_above,first_step,entered_corner,inaction_exhausts,second_step,third_step,
    no_machines,recovery_forever⟩

end MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Experiment.PostShock
end
