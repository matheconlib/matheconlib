/-
Copyright (c) 2026 Ruiz Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ruiz Chen
-/
module

import MathEconLib.Epistemic
import MathEconLib.Probability.FinDist.Measure

/-!
# Partition posteriors and finite conditioning

A client that connects the epistemic layer to finite distributions. For a finite distribution
`d` and an information cell of positive probability, the partition posterior under the measure
of `d` is the probability that the conditional distribution `d.conditionalOn` gives the event.

The hypothesis that the cell has positive probability is needed. On a null cell the partition
posterior is zero for every event, including the whole space, while `FinDist.conditionalOnOrSelf`
returns the original distribution.
-/

-- This module only contains test declarations, which are not part of the library's public API.
set_option linter.privateModule false

open MeasureTheory Setoid MathEconLib.Probability MathEconLib.Epistemic

namespace MathEconLibTest.Epistemic.FinDist

open Classical in
/-- On an information cell of positive probability, the partition posterior is the probability of
the event under the finite conditional distribution given the cell. -/
theorem toReal_posterior_eq_probEvent_conditionalOn {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (d : FinDist α) (P : Partitions α) (E : Set α) (ω : α)
    (hpos : 0 < d.probEvent (P.partOf ω)) :
    (posterior P d.toMeasure E ω).toReal = (d.conditionalOn (P.partOf ω) hpos).probEvent E := by
  rw [posterior, ENNReal.toReal_div, FinDist.probEvent_conditionalOn, Set.inter_comm,
    ← measureReal_def, ← measureReal_def, FinDist.toMeasure_real_apply d .of_discrete,
    FinDist.toMeasure_real_apply d .of_discrete]

#print axioms toReal_posterior_eq_probEvent_conditionalOn

end MathEconLibTest.Epistemic.FinDist
