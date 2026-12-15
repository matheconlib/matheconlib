/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

import MathEconLibExamples.Macroeconomics.GalorWeil.InnovationCrossing
import Mathlib.Tactic.NormNum

/-!
# Concrete task threshold and finite innovation crossing

The indispensable task difficulties are 1 and 2. The initial stocks are A₀ = 2
and M₀ = 1, and the theorem's lower bound guarantees strict crossing by date 2.
Human productivity is constant at one: this satisfies the crossing theorem's
weak monotonicity premise, but not the paper's strict productivity derivative
assumption. These are exact API applications, not a calibration or a claim
about the complete economic equilibrium.

## References

Oded Galor (2026), *The Third Great Transition: From Human-Bound to Autonomous
AI-Driven Innovation*, CESifo Working Paper 13163, equations (6), (8)–(13)
and Proposition 1. <https://www.ifo.de/DocDL/cesifo1_wp13163.pdf>
-/

set_option linter.privateModule false

noncomputable section
open MathEconLibExamples.Macroeconomics.GalorWeil.ThirdTransition

namespace MathEconLibTest.Macroeconomics.GalorInnovation

private def tasks : Finset ℕ := {1, 2}

private theorem tasks_nonempty : tasks.Nonempty := by simp [tasks]

private theorem two_task_threshold :
    threshold tasks tasks_nonempty (fun j : ℕ => (j : ℝ)) = 2 := by
  apply le_antisymm
  · apply (threshold_le_iff tasks tasks_nonempty _ _).mpr
    intro j hj
    simp only [tasks, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> norm_num
  · exact Finset.le_sup' (fun j : ℕ => (j : ℝ)) (by simp [tasks] : 2 ∈ tasks)

private def economy : Dynamics where
  p := 1
  q := 2
  T := threshold tasks tasks_nonempty (fun j : ℕ => (j : ℝ))
  chiA := 1
  chiM := 1
  theta := 1
  omega := 1 / 2
  rho := 1 / 2
  xi := 1 / 2
  alpha := 1
  beta := 1 / 2
  effortA := 1
  effortM := 1
  eta := fun _ => 1

private theorem economy_valid : economy.Valid := by
  constructor <;> norm_num [economy, two_task_threshold]

private theorem productivity_monotone : MonotoneOn economy.eta (Set.Ioi 0) := by
  intro a ha b hb hab
  exact le_rfl

/-- The maximum task requirement is exactly two. -/
example : economy.T = 2 := two_task_threshold

/-- All indispensable tasks are feasible at equality, but autonomous flow is zero. -/
example : Feasible tasks (fun j : ℕ => (j : ℝ)) 2 ∧
    effective economy.p economy.q economy.T economy.chiA economy.theta 2 2 = 0 := by
  simpa only [economy, two_task_threshold] using
    feasible_at_threshold_zero tasks tasks_nonempty (fun j : ℕ => (j : ℝ))
      economy.p economy.q economy.chiA economy.theta 2

/-- The source-based lower bound on capability gain evaluates to one. -/
example : economy.minimumGain 2 1 = 1 := by
  norm_num [Dynamics.minimumGain, Dynamics.humanM, humanIntensity,
    economy, two_task_threshold]

/-- A numerical horizon follows by applying the general crossing theorem. -/
example : economy.T < (economy.stocks 2 1 2).2 := by
  apply Dynamics.crosses_by economy_valid productivity_monotone
    (by norm_num) (by norm_num)
  norm_num [Dynamics.minimumGain, Dynamics.humanM, humanIntensity,
    economy, two_task_threshold]

/-- The actual path eventually gains strictly from autonomous innovation in both sectors. -/
example : ∃ N : ℕ, ∀ t ≥ N, let x := economy.stocks 2 1 t
    economy.T < x.2 ∧ economy.knowledgeHumanGrowth x.2 < economy.knowledgeGrowth x.1 x.2 ∧
      economy.capabilityHumanGrowth x.1 x.2 < economy.capabilityGrowth x.1 x.2 :=
  Dynamics.eventually_operational economy_valid productivity_monotone
    (by norm_num) (by norm_num)

end MathEconLibTest.Macroeconomics.GalorInnovation

end
