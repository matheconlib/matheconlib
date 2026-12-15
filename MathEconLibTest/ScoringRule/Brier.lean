/-
Copyright (c) 2026 Bradford Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bradford Cowgill
-/
module

import MathEconLib.ScoringRule

/-! # Brier rewards and regret through the public scoring API -/

set_option linter.privateModule false

open MeasureTheory MathEconLib.ScoringRule MathEconLib.Probability

namespace MathEconLibTest.ScoringRuleBrier

local instance : MeasurableSpace (Fin 2) := ⊤

private noncomputable def pointLaw (y : Fin 2) : (Set.univ : Set (ProbabilityMeasure (Fin 2))) :=
  ⟨ProbabilityMeasure.equivStdSimplex.symm (FinDist.pure y), Set.mem_univ _⟩

example : brier (pointLaw 1) 0 = -1 := by
  norm_num [brier_apply, pointLaw, Fin.sum_univ_two]

example : brier.regret (pointLaw 0) (pointLaw 1) = 2 := by
  norm_num [brier_regret, pointLaw, Fin.sum_univ_two]

example : (brier (Ω := Fin 2)).IsStrictlyProper := brier_isStrictlyProper

end MathEconLibTest.ScoringRuleBrier
