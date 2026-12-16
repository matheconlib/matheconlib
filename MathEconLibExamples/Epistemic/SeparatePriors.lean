/-
Copyright (c) 2026 Ruiz Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ruiz Chen
-/
module

public import MathEconLib.Epistemic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.NormNum

/-!
# Common belief without a common prior

Two states, `true` and `false`, and two agents who learn nothing: each has the partition with a
single part. The first agent's prior gives the state `true` weight `1` and `false` weight `2`,
the second agent's gives them weights `2` and `1`. For the event `E = {true}` the first agent
reports `1/3` and the second `2/3` at both states.

The posterior profile `(1/3, 2/3)` is common knowledge at every state, and it is common
`1`-belief in the sense of `IsCommonBeliefAtWithPriors`, with the whole space as witness. The
reports differ by `1/3`. So common knowledge and common `p`-belief of a posterior profile do not
bound the disagreement when the priors differ: the common prior in `aumann_agreement_of_commonPrior`
and `abs_toReal_sub_le_of_isCommonBeliefAt` is used.
-/

@[expose] public section

open MeasureTheory Setoid MathEconLib.Epistemic
open scoped ENNReal

namespace MathEconLib.Epistemic.SeparatePriorsExample

/-- The first agent's prior: weight `1` on `true` and `2` on `false`. -/
noncomputable def prior₁ : Measure Bool := Measure.dirac true + 2 • Measure.dirac false

/-- The second agent's prior: weight `2` on `true` and `1` on `false`. -/
noncomputable def prior₂ : Measure Bool := 2 • Measure.dirac true + Measure.dirac false

/-- The priors of the two agents. -/
noncomputable def prior : Fin 2 → Measure Bool := ![prior₁, prior₂]

/-- The reports of the two agents. -/
noncomputable def report : Fin 2 → ℝ≥0∞ := ![1 / 3, 2 / 3]

/-- The event that the state is `true`. -/
abbrev E : Set Bool := {true}

/-- The first agent, who learns nothing, gives `E` probability `1/3` at every state. -/
theorem posterior_prior₁ (ω : Bool) : posterior ⊤ prior₁ E ω = 1 / 3 := by
  simp [posterior, prior₁]
  norm_num

/-- The second agent, who learns nothing, gives `E` probability `2/3` at every state. -/
theorem posterior_prior₂ (ω : Bool) : posterior ⊤ prior₂ E ω = 2 / 3 := by
  simp [posterior, prior₂]
  norm_num

/-- Every agent's report is its posterior of `E`, at every state. -/
theorem posterior_eq_report (i : Fin 2) (ω : Bool) : posterior ⊤ (prior i) E ω = report i := by
  fin_cases i
  · exact posterior_prior₁ ω
  · exact posterior_prior₂ ω

/-- The posterior profile `(1/3, 2/3)` is common knowledge at every state. -/
theorem posteriorProfile_commonKnowledge (ω : Bool) :
    ((⊤ : Partitions Bool) ⊔ ⊤).partOf ω ⊆
      {ω' | posterior ⊤ prior₁ E ω' = 1 / 3 ∧ posterior ⊤ prior₂ E ω' = 2 / 3} :=
  fun ω' _ ↦ ⟨posterior_prior₁ ω', posterior_prior₂ ω'⟩

/-- The posterior profile `(1/3, 2/3)` is common `1`-belief at every state, each agent using its
own prior. -/
theorem posteriorProfile_commonBelief (ω : Bool) :
    IsCommonBeliefAtWithPriors (fun _ : Fin 2 ↦ (⊤ : Partitions Bool)) prior 1
      {ω' | ∀ i, posterior ⊤ (prior i) E ω' = report i} ω := by
  have hC : {ω' : Bool | ∀ i, posterior ⊤ (prior i) E ω' = report i} = Set.univ :=
    Set.eq_univ_of_forall fun ω' i ↦ posterior_eq_report i ω'
  have h1 : ∀ i (ω' : Bool), posterior ⊤ (prior i) Set.univ ω' = 1 := fun i ω' ↦ by
    apply posterior_univ <;> fin_cases i <;> simp [prior, prior₁, prior₂]
  refine ⟨Set.univ, Set.mem_univ ω, fun i ω' _ ↦ (h1 i ω').ge, fun i ω' _ ↦ ?_⟩
  rw [hC]
  exact (h1 i ω').ge

/-- The two reports differ, so the bound `2 * (1 - p)` at `p = 1` fails for them. -/
theorem not_abs_report_sub_le :
    ¬|(report 0).toReal - (report 1).toReal| ≤ 2 * (1 - (1 : ℝ≥0∞).toReal) := by
  norm_num [report, ENNReal.toReal_div]

end MathEconLib.Epistemic.SeparatePriorsExample
