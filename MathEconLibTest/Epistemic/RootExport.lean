/-
Copyright (c) 2026 Ruiz Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ruiz Chen
-/
module

import MathEconLib

/-!
# The epistemic layer through the root import

This client imports only `MathEconLib`. It checks that the root import exports the epistemic
layer and the partition lemmas it rests on: the declarations below are found and usable without
importing `MathEconLib.Epistemic` or a leaf module. The statements themselves are pinned in
`MathEconLibTest.Epistemic.Compatibility`, which imports the topic umbrella.
-/

-- This module only contains test declarations, which are not part of the library's public API.
set_option linter.privateModule false

open MeasureTheory Setoid MathEconLib.Epistemic
open scoped ENNReal

namespace MathEconLibTest.Epistemic.RootExport

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- Agents with a common prior and the same information agree at every state: a client of
`posterior`, `Setoid.Partitions.partOf` and `aumann_agreement_iSup_of_commonPrior`. -/
theorem agreement_client {μ : Measure Ω} [IsFiniteMeasure μ] {P : ι → Partitions Ω}
    (hP : ∀ i, (P i).Measurable) (hpos : ∀ i, ∀ s ∈ P i, 0 < μ s) {E : Set Ω}
    (hE : MeasurableSet E) (ω : Ω) {p : ι → ℝ≥0∞}
    (h : ∀ ω' ∈ (⨆ i, P i).partOf ω, ∀ i, posterior (P i) μ E ω' = p i) (i j : ι) :
    p i = p j :=
  aumann_agreement_iSup_of_commonPrior hP hpos hE ω h i j

/-- A client of the common-belief API: a common `p`-belief under a common prior is one for the
constant family of priors, and a measurable witness gives the approximate agreement bound. -/
theorem commonBelief_client {μ : Measure Ω} [IsFiniteMeasure μ] {P : ι → Partitions Ω}
    (hP : ∀ i, (P i).Measurable) (hpos : ∀ i, ∀ s ∈ P i, 0 < μ s) {E : Set Ω}
    (hE : MeasurableSet E) (ω : Ω) {p : ℝ≥0∞} (hp : 0 < p) {r : ι → ℝ≥0∞}
    (h : IsCommonBeliefAtWithPriors P (fun _ ↦ μ) p {ω | ∀ i, posterior (P i) μ E ω = r i} ω)
    (i j : ι) : |(r i).toReal - (r j).toReal| ≤ 2 * (1 - p.toReal) :=
  abs_toReal_sub_le_of_isCommonBeliefAt hP hpos hE ω hp h i j

#print axioms agreement_client
#print axioms commonBelief_client

end MathEconLibTest.Epistemic.RootExport
