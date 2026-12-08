/-
Copyright (c) 2026 Ruiz Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ruiz Chen
-/
module

import MathEconLibExamples

/-!
# Regression checks for the worked epistemic models

The models are developed in `MathEconLibExamples.Epistemic.FourState` and
`MathEconLibExamples.Epistemic.SeparatePriors` and imported here through the examples umbrella.
Each check restates a conclusion of a model, so that a change to the model or to a library
statement that it applies breaks the build.
-/

-- This module only contains anonymous compile-time clients.
set_option linter.privateModule false

open MeasureTheory Setoid MathEconLib.Epistemic
open scoped ENNReal

/-! ## The four-state grid -/

section FourState

open MathEconLib.Epistemic.FourStateExample

/-- The posterior profile `(1, 1/2)` at the state `0` is not common knowledge. -/
example :
    posterior rows uniform E 0 ≠ posterior columns uniform E 0 ∧
      ¬(rows ⊔ columns).partOf 0 ⊆
        {ω | posterior rows uniform E ω = 1 ∧ posterior columns uniform E ω = 1 / 2} :=
  posteriorProfile_not_commonKnowledge

/-- The posterior profile `(1, 1/2)` at the state `0` is not common `9/10`-belief. -/
example :
    ¬IsCommonBeliefAt ![rows, columns] uniform (9 / 10)
      {ω | ∀ i, posterior (![rows, columns] i) uniform E ω = ![1, 1 / 2] i} 0 :=
  posteriorProfile_not_commonBelief

/-- Distinct priors that satisfy the hypotheses of the modular agreement theorem. -/
example : uniform ≠ balanced ∧
    (∀ ω, posterior rows uniform G ω = 1 / 2) ∧ (∀ ω, posterior columns balanced G ω = 1 / 2) ∧
      ∀ ω, posterior (rows ⊔ columns) uniform G ω = posterior (rows ⊔ columns) balanced G ω :=
  ⟨uniform_ne_balanced, posterior_rows_uniform, posterior_columns_balanced,
    posterior_sup_uniform_eq_balanced⟩

/-- The modular agreement theorem applied with those priors. -/
example (ω : Fin 4) {p₁ p₂ : ℝ≥0∞}
    (h : (rows ⊔ columns).partOf ω ⊆
      {ω' | posterior rows uniform G ω' = p₁ ∧ posterior columns balanced G ω' = p₂}) :
    p₁ = p₂ :=
  agreement_of_distinct_priors ω h

/-- A common-knowledge posterior profile with unequal entries, and the hypothesis of the modular
theorem that fails for it. -/
example (ω : Fin 4) :
    (rows ⊔ columns).partOf ω ⊆
        {ω' | posterior rows uniform G ω' = 1 / 2 ∧ posterior columns skewed G ω' = 3 / 4} ∧
      posterior (rows ⊔ columns) uniform G ω ≠ posterior (rows ⊔ columns) skewed G ω :=
  ⟨posteriorProfile_commonKnowledge ω, posterior_sup_uniform_ne_skewed ω⟩

end FourState

/-! ## Separate priors -/

section SeparatePriors

open MathEconLib.Epistemic.SeparatePriorsExample

/-- With separate priors, the posterior profile `(1/3, 2/3)` is common knowledge and common
`1`-belief at every state, and its entries differ by more than `2 * (1 - 1)`. -/
example (ω : Bool) :
    ((⊤ : Partitions Bool) ⊔ ⊤).partOf ω ⊆
        {ω' | posterior ⊤ prior₁ E ω' = 1 / 3 ∧ posterior ⊤ prior₂ E ω' = 2 / 3} ∧
      IsCommonBeliefAtWithPriors (fun _ : Fin 2 ↦ (⊤ : Partitions Bool)) prior 1
        {ω' | ∀ i, posterior ⊤ (prior i) E ω' = report i} ω ∧
      ¬|(report 0).toReal - (report 1).toReal| ≤ 2 * (1 - (1 : ℝ≥0∞).toReal) :=
  ⟨posteriorProfile_commonKnowledge ω, posteriorProfile_commonBelief ω, not_abs_report_sub_le⟩

end SeparatePriors

#print axioms MathEconLib.Epistemic.FourStateExample.posteriorProfile_not_commonKnowledge
#print axioms MathEconLib.Epistemic.FourStateExample.posteriorProfile_not_commonBelief
#print axioms MathEconLib.Epistemic.FourStateExample.agreement_of_distinct_priors
#print axioms MathEconLib.Epistemic.FourStateExample.posterior_sup_uniform_ne_skewed
#print axioms MathEconLib.Epistemic.SeparatePriorsExample.posteriorProfile_commonBelief
