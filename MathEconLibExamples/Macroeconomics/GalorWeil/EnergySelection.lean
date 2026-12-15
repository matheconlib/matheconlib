/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.EnergyDirection
public import MathEconLibExamples.Macroeconomics.GalorWeil.EnergyRecovery
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Direction of energy research

An indivisible research opportunity can be assigned to either project, with
continuous effort and deployment within each project. AI assistance can target
either line of research. The qualification requirement is unchanged.
-/

@[expose] public section
noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Energy

def pair (j l x : Project) : Prop := x = j ∨ x = l

theorem contest {m : Market} {j l : Project} (hj : Admissible m j)
    (hl : Admissible m l) :
    (Wins m (pair j l) j ↔ score m l ≤ score m j) ∧
    (Wins m (pair j l) l ↔ score m j ≤ score m l) := by
  have ha : ∀ x, pair j l x → Admissible m x := by
    intro x hx
    rcases hx with rfl | rfl
    · exact hj
    · exact hl
  constructor
  · rw [wins_iff (show pair j l j from Or.inl rfl) ha]
    constructor
    · exact fun h => h l (Or.inr rfl)
    · intro h x hx
      rcases hx with rfl | rfl
      · exact le_rfl
      · exact h
  · rw [wins_iff (show pair j l l from Or.inr rfl) ha]
    constructor
    · exact fun h => h j (Or.inl rfl)
    · intro h x hx
      rcases hx with rfl | rfl
      · exact h
      · exact le_rfl

namespace Town

/-- Both projects are optimal at the cutoff. AI services here shift research
productivity, without directly changing the household's education technology. -/
theorem optimal_direction {I : ℝ} (hI : 0 ≤ I) :
    let j := solar (solarProductivity I)
    (Wins market (pair j nuclear) j ↔ 32 / 229 ≤ I) ∧
    (Wins market (pair j nuclear) nuclear ↔ I ≤ 32 / 229) := by
  dsimp only
  obtain ⟨hs, hn⟩ := contest (solar_admissible (solarProductivity_pos hI)) nuclear_admissible
  constructor
  · rw [hs, ← not_lt, direction_nuclear_iff hI, not_lt]
  · rw [hn, ← not_lt, direction_solar_iff hI, not_lt]

/-- When AI services are imported from a research frontier with capability M and
knowledge A, the existing activation rule suffices to specialize the switch. -/
theorem frontier_switch {T M A : ℝ} (hM : 0 ≤ M) (hA : 0 < A) :
    let j := solar (solarProductivity (autonomous T M A))
    Wins market (pair j nuclear) j ↔ 32 / 229 ≤ activation T M * (M / A) :=
  (optimal_direction (autonomous_nonneg hM hA)).1

/-- Increasing research productivity leaves qualification conditional on discovery
unchanged. Any safety improvement remains contingent on independent verification. -/
def assistedNuclear := assist nuclear 4

theorem assisted_admissible : Admissible market assistedNuclear := by
  constructor <;> norm_num [market, assistedNuclear, assist, nuclear, UnitChoice, Δ, d,
    Experiment.PostShock.D0, Experiment.PostShock.R1]

theorem assisted_effort : effort market assistedNuclear = 3 / 4 := by
  have hp : prize market assistedNuclear = 5 / 8 := nuclear_prize
  rw [effort, hp]
  norm_num [choose, cost, market, assistedNuclear, assist, nuclear]

theorem assisted_score : score market assistedNuclear = 9 / 64 := by
  have hp : prize market assistedNuclear = 5 / 8 := nuclear_prize
  rw [score, hp, assisted_effort]
  norm_num [reward, cost, market, assistedNuclear, assist, nuclear]

theorem assisted_draw : draw market assistedNuclear d true = 7 / 128 := by
  have hx : deploy market assistedNuclear = 1 := nuclear_deploy
  rw [draw, assisted_effort, hx]
  norm_num [computing, assistedNuclear, assist, nuclear, Δ]

theorem assisted_exhaustion :
    (Experiment.PostShock.drawStep (draw market assistedNuclear d false)
      Experiment.PostShock.shocked).R = 0 := by
  rw [draw, assisted_effort]
  norm_num [computing, assistedNuclear, assist, nuclear, Experiment.PostShock.drawStep,
    Experiment.PostShock.shocked, stockNext, renewal, d, Experiment.PostShock.D0,
    Experiment.PostShock.R1]

/-- The calculations compare the winner with every feasible deviation in effort,
deployment and research direction, including exit. -/
theorem choices :
    Wins market (pair (solar (13/29)) nuclear) nuclear ∧
    Wins market (pair (solar 1) nuclear) (solar 1) ∧
    Wins market (pair (solar 1) assistedNuclear) assistedNuclear := by
  refine ⟨(contest low_solar_admissible nuclear_admissible).2.mpr strict_reversal.1.le,
    (contest high_solar_admissible nuclear_admissible).1.mpr strict_reversal.2.le,
    (contest high_solar_admissible assisted_admissible).2.mpr ?_⟩
  rw [assisted_score, high_solar_score]
  norm_num

/-- Either project leaves too much pressure when the service externality is unpriced. -/
theorem unpriced {j : Project} (h : pair (solar 1) nuclear j) :
    recoveryProbability zeroPrice j = 0 := by
  rcases h with rfl | rfl
  · exact unpriced_solar
  · exact unpriced_nuclear

end Town
end MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Energy
end
