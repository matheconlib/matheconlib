/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.EnergyRecovery
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Permanent recovery for an interval of emergency withdrawals

The two emergency periods share a withdrawal in `[0,7 / 128]`. Afterward the
existing human conservation technology applies, as in `Recovers`.
-/

@[expose] public section
noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Energy.Town

open Experiment Experiment.PostShock

private def stageTwo (R : ℝ) : World :=
  ⟨⟨0,2214 / 2969,(10281745152 / 256447375)*R/(4059 / 2000),4059 / 2000⟩,
    10281745152 / 256447375,0,R⟩

private def stageThree (R : ℝ) : World :=
  ⟨⟨7295 / 75531,24354 / 17059,
    (60828273139968 / 624962252875)*R/(2759222961 / 662608000),2759222961 / 662608000⟩,
    60828273139968 / 624962252875,0,R⟩

private theorem stageTwo_step {D R : ℝ} (hR : stockNext 1 shocked.R D = R) :
    drawStep D shocked = stageTwo R := by
  have hg : rate economy shocked.s = 2214 / 2969 := by
    norm_num [rate,economy,shocked,Historical.G]
  have hs : school economy shocked.s = 0 := by
    rw [school,hg]; norm_num [economy,Return.E]
  simp only [drawStep,resourceStep,step,hg,hs,shocked_births,hR]
  norm_num [shocked,stageTwo,R1]
  ring

private theorem stageTwo_income {R : ℝ} (hR : 48 / 125 ≤ R) :
    2 < z economy (stageTwo R).s := by
  have hx : 0 < (stageTwo R).s.x := by
    norm_num [stageTwo]
    linarith
  obtain ⟨hp,hs⟩ := income_sq (s := (stageTwo R).s)
    (by norm_num [stageTwo]) (by norm_num [stageTwo]) hx
  have hh : 4 < Return.H (stageTwo R).s.e (stageTwo R).s.g * (stageTwo R).s.x := by
    norm_num [Return.H,stageTwo]
    linarith
  nlinarith

private theorem stageTwo_viable {R : ℝ} (hR : 48 / 125 ≤ R) :
    viable economy (stageTwo R).s := by
  refine ⟨by norm_num [stageTwo],by norm_num [stageTwo],?_,by norm_num [stageTwo],?_⟩
  · norm_num [stageTwo]
    linarith
  · change (1 / 2:ℝ) < z economy (stageTwo R).s
    linarith [stageTwo_income hR]

private theorem stageThree_step {D R S : ℝ} (hR : 48 / 125 ≤ R)
    (hS : stockNext 1 R D = S) : drawStep D (stageTwo R) = stageThree S := by
  have ht : time economy (z economy (stageTwo R).s) = 3 / 4 := by
    apply time_eq_high regular (by linarith [stageTwo_income hR])
    norm_num [frontier,economy]
    exact (stageTwo_income hR).le
  have hn : births economy (stageTwo R).s = 679779 / 331304 := by
    rw [births,ht]
    norm_num [school,rate,GalorWeil.cost,economy,stageTwo,Historical.G,Return.E]
  have hg : rate economy (stageTwo R).s = 24354 / 17059 := by
    norm_num [rate,economy,stageTwo,Historical.G]
  have hs : school economy (stageTwo R).s = 7295 / 75531 := by
    rw [school,hg]; norm_num [economy,Return.E]
  have hr : R ≠ 0 := by linarith
  simp only [drawStep,resourceStep,step,hg,hs,hn,
    show (stageTwo R).R = R from rfl,hS]
  norm_num [stageTwo,stageThree]
  field_simp [hr]
  ring

private theorem stageThree_reserve {R : ℝ} (hlo : 1 / 2 ≤ R) (hhi : R ≤ 1) :
    HumanReserve (stageThree R) := by
  have he : 0 ≤ (stageThree R).s.e := by norm_num [stageThree]
  have hg : 0 ≤ (stageThree R).s.g := by norm_num [stageThree]
  have hx : 0 < (stageThree R).s.x := by
    norm_num [stageThree]
    linarith
  obtain ⟨hp,hs⟩ := income_sq he hg hx
  have hh : 4 < Return.H (stageThree R).s.e (stageThree R).s.g * (stageThree R).s.x := by
    norm_num [Return.H,stageThree]
    linarith
  have hi : 2 < z economy (stageThree R).s := by nlinarith
  refine ⟨⟨rfl,?_,hlo,hhi,?_,?_,⟨he,hg,hx,?_,?_⟩,hi⟩,?_⟩ <;>
    first | (change (1 / 2:ℝ) < z economy (stageThree R).s; linarith) |
      norm_num [stageThree]

private theorem stageThree_above {R : ℝ} (hlo : 1 / 2 ≤ R) (hhi : R ≤ 1) :
    AboveBoth economy (stageThree R).s := by
  have h := stageThree_reserve hlo hhi
  refine ⟨h.alive,by norm_num [stageThree],?_⟩
  rw [consumption_formula regular h.alive]
  apply lt_of_lt_of_le _ (le_max_right _ _)
  change (1 / 2:ℝ) < (1-3 / 4)*z economy (stageThree R).s
  linarith [h.income]

/-- The complete interval of emergency withdrawals used by the energy examples
supports recovery and permanent conservation after the two-period contract. -/
theorem recovers_range {D : ℝ} (hD : 0 ≤ D) (hu : D ≤ 7 / 128) : Recovers D := by
  let R := R1 + renewal 1 R1 - D
  have hR : 48 / 125 ≤ R ∧ R ≤ 11 / 25 := by
    dsimp [R,renewal,R1]
    constructor <;> linarith
  have hsR : stockNext 1 shocked.R D = R := by
    change max 0 R = R
    exact max_eq_right (by linarith [hR.1])
  let S := R + renewal 1 R - D
  have hS : 1 / 2 ≤ S ∧ S ≤ 1 := by
    have hm := mul_nonneg (sub_nonneg.mpr hR.1)
      (show 0 ≤ 2 - R - 48 / 125 by linarith [hR.2])
    dsimp [S,renewal]
    constructor <;> nlinarith [hR.1,hR.2,sq_nonneg R]
  have hsS : stockNext 1 R D = S := by
    change max 0 S = S
    exact max_eq_right (by linarith [hS.1])
  unfold Recovers
  dsimp only
  rw [stageTwo_step hsR,stageThree_step hR.1 hsS]
  refine ⟨by change 0 < R; linarith [hR.1],stageTwo_viable hR.1,
    stageTwo_income hR.1,?_⟩
  intro t
  cases t with
  | zero => exact ⟨hS.1,stageThree_above hS.1 hS.2⟩
  | succ t => exact human_escape (stageThree_reserve hS.1 hS.2) t

end MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Energy.Town
end
