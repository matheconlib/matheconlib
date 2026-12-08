/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib.ScoringRule

/-! # Public scoring-rule API pins -/

open MeasureTheory MathEconLib

namespace MathEconLibTest.ScoringRuleContract

variable {Ω : Type*} [MeasurableSpace Ω] {D E : Set (ProbabilityMeasure Ω)}
  (S : ScoringRule D)

example (P Q : D) :
    S.expectedScore P Q = ∫ y, S Q y ∂(P.val : Measure Ω) := rfl

example (P : D) :
    S.truthfulScore P = ∫ y, S P y ∂(P.val : Measure Ω) := rfl

example (P Q : D) : S.regret P Q = S.truthfulScore P - S.expectedScore P Q := rfl

example : S.HasIntegrableScores ↔ ∀ P Q : D, Integrable (S Q) (P.val : Measure Ω) := Iff.rfl

example : S.IsProper ↔
    (∀ P Q : D, Integrable (S Q) (P.val : Measure Ω)) ∧
      ∀ P Q : D, S.expectedScore P Q ≤ S.truthfulScore P := S.isProper_iff

example : S.IsStrictlyProper ↔
    (∀ P Q : D, Integrable (S Q) (P.val : Measure Ω)) ∧
      ∀ P Q : D, Q ≠ P → S.expectedScore P Q < S.truthfulScore P := S.isStrictlyProper_iff

example (h : S.IsProper) (P : D) : IsMaxOn (S.expectedScore P) Set.univ P := h.isMaxOn P

example (h : S.IsProper) (P Q : D) : 0 ≤ S.regret P Q := h.regret_nonneg P Q

example (h : S.IsStrictlyProper) (P Q : D) : S.regret P Q = 0 ↔ Q = P :=
  h.regret_eq_zero_iff P Q

example (h : E ⊆ D) (P Q : E) :
    (S.restrict h).expectedScore P Q = S.expectedScore (Set.inclusion h P) (Set.inclusion h Q) :=
  S.expectedScore_restrict h P Q

end MathEconLibTest.ScoringRuleContract
