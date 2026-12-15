/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.EnergyProjects
public import MathEconLibExamples.Macroeconomics.GalorWeil.EnergyInvestment
public import MathEconLibExamples.Macroeconomics.GalorWeil.EnergyThreshold
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# The probability of permanent recovery from a common subsistence state

The energy contract spans the two emergency periods. The realized design
is fixed for both. Displacement can end licensing rents without undoing
an installation. From the third date the established resource-saving
production technology is available to the town. The recovery event checks
all future generations. A failed contract never gets a second draw.
-/

@[expose] public section
noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Energy.Town

open Experiment Experiment.PostShock

/-- Consumption clears the floor first. From the next cohort onward adults
are educated, consume above subsistence and retain at least half the stock. -/
def Recovers (D : ℝ) : Prop :=
  let w := drawStep D shocked
  let v := drawStep D w
  0 < w.R ∧ viable economy w.s ∧ 2 < z economy w.s ∧
    ∀ t, 1 / 2 ≤ (humanPath v t).R ∧ AboveBoth economy (humanPath v t).s

theorem recovers_reduced : Recovers (1 / 32) := by
  unfold Recovers
  dsimp only
  rw [second_step, third_step]
  refine ⟨?_, repaired_properties.1, repaired_properties.2.2, ?_⟩
  · norm_num [repaired, R2, R1, renewal]
  · intro t
    exact recovery_forever t

theorem exhausted {D : ℝ} (h : (drawStep D shocked).R = 0) : ¬ Recovers D :=
  fun hc => (ne_of_gt hc.1) h

/-- Probability on the two actual continuations, conditional on the initial shock. -/
def recoveryProbability (m : Market) (j : Project) : ℝ := by
  classical
  exact chance m j * (if Recovers (draw m j d true) then 1 else 0) +
    (1 - chance m j) * (if Recovers (draw m j d false) then 1 else 0)

theorem recovery_formula {m : Market} {j : Project}
    (hs : draw m j d true = 1 / 32)
    (hf : (drawStep (draw m j d false) shocked).R = 0) :
    recoveryProbability m j = chance m j := by
  classical
  have hr : Recovers (draw m j d true) := hs.symm ▸ recovers_reduced
  simp only [recoveryProbability, ite_eq_left hr, ite_eq_right (exhausted hf),
    mul_one, mul_zero, add_zero]

theorem unassisted_probability : recoveryProbability market nuclear = 9 / 40 :=
  (recovery_formula nuclear_success_draw nuclear_failure_exhausts).trans nuclear_chance

theorem assisted_probability : recoveryProbability market (solar 1) = 2 / 5 :=
  (recovery_formula high_solar_success_draw high_solar_failure_exhausts).trans high_solar_chance

/-- If the best deployment still exhausts the stock, the failed branch
does as well. This result uses only the physical ordering of withdrawals. -/
theorem no_recovery {m : Market} {j : Project}
    (ha : 0 ≤ j.avoided)
    (hs : (drawStep (draw m j d true) shocked).R = 0) :
    recoveryProbability m j = 0 := by
  have hx : 0 ≤ deploy m j := (choose_feasible _ _).1
  have hd : draw m j d true ≤ draw m j d false := by
    simp only [draw, ite_true, Bool.false_eq_true, ite_false, sub_zero]
    exact sub_le_self _ (mul_nonneg ha hx)
  have hf : (drawStep (draw m j d false) shocked).R = 0 := by
    apply le_antisymm _ (stockNext_nonneg _ _ _)
    rw [← hs]
    exact max_le_max le_rfl (by linarith :
      shocked.R + renewal 1 shocked.R - draw m j d false ≤
        shocked.R + renewal 1 shocked.R - draw m j d true)
  simp [recoveryProbability, exhausted hs, exhausted hf]

theorem unpriced_solar : recoveryProbability zeroPrice (solar 1) = 0 :=
  no_recovery zero_price_solar_admissible.avoided zero_price_solar_success_exhausts

theorem unpriced_nuclear : recoveryProbability zeroPrice nuclear = 0 := by
  apply no_recovery nuclear_admissible.avoided
  have hx : deploy zeroPrice nuclear = 44981/917504 := zero_price_solar_deploy
  have hc : 0 ≤ computing nuclear (effort zeroPrice nuclear) :=
    div_nonneg (mul_nonneg nuclear_admissible.footprint (sq_nonneg _)) (by norm_num)
  have hlim : shocked.R + renewal 1 shocked.R ≤ d - nuclear.avoided * deploy zeroPrice nuclear := by
    rw [hx]
    norm_num [shocked, R1, renewal, nuclear, Δ, d, D0]
  change max 0 (shocked.R + renewal 1 shocked.R - draw zeroPrice nuclear d true) = 0
  apply max_eq_left
  simp only [draw, ite_true]
  linarith

end MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Energy.Town
end
