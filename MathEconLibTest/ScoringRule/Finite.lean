/-
Copyright (c) 2026 Sven Hardy Benson, Bradford Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson, Bradford Cowgill
-/
module

import MathEconLib.ScoringRule

/-! # Finite expected scores and propriety through the public API -/

open MeasureTheory MathEconLib
open scoped BigOperators

namespace MathEconLibTest.ScoringRuleFinite

variable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
variable {D : Set (ProbabilityMeasure Ω)} (S : ScoringRule D)

example (P Q : D) :
    S.expectedScore P Q = ∑ y, (ProbabilityMeasure.equivStdSimplex P.val) y * S Q y :=
  S.expectedScore_eq_sum P Q

example : S.IsProper ↔ ∀ P Q : D,
    (∑ y, (ProbabilityMeasure.equivStdSimplex P.val) y * S Q y) ≤
      ∑ y, (ProbabilityMeasure.equivStdSimplex P.val) y * S P y :=
  S.isProper_iff_sum

example : S.IsStrictlyProper ↔ ∀ P Q : D, Q ≠ P →
    (∑ y, (ProbabilityMeasure.equivStdSimplex P.val) y * S Q y) <
      ∑ y, (ProbabilityMeasure.equivStdSimplex P.val) y * S P y :=
  S.isStrictlyProper_iff_sum

end MathEconLibTest.ScoringRuleFinite
