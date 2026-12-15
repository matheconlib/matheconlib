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

example (h : S.IsStrictlyProper) (P Q : D) (hQP : Q ≠ P) :
    S.expectedScore P Q < S.truthfulScore P := h.expectedScore_lt P Q hQP

example (h : S.IsProper) (hED : E ⊆ D) : (S.restrict hED).IsProper :=
  h.restrict hED

example (h : S.IsStrictlyProper) (hED : E ⊆ D) : (S.restrict hED).IsStrictlyProper :=
  h.restrict hED

example (T : ScoringRule D) (a : ℝ) (Q : D) (y : Ω) :
    (a • S + T) Q y = a * S Q y + T Q y := rfl


/-! ## Positive affine invariance -/

example (a : ℝ) (b : Ω → ℝ) (Q : D) (y : Ω) :
    S.affine a b Q y = a * S Q y + b y := S.affine_apply a b Q y

example (a : ℝ) (b : Ω → ℝ) (hS : S.HasIntegrableScores)
    (hb : ∀ P : D, Integrable b (P.val : Measure Ω)) :
    (S.affine a b).HasIntegrableScores := S.hasIntegrableScores_affine a b hS hb

example (a : ℝ) (b : Ω → ℝ) (hS : S.HasIntegrableScores)
    (hb : ∀ P : D, Integrable b (P.val : Measure Ω)) (P Q : D) :
    (S.affine a b).expectedScore P Q =
      a * S.expectedScore P Q + ∫ y, b y ∂(P.val : Measure Ω) :=
  S.expectedScore_affine a b hS hb P Q

example (a : ℝ) (b : Ω → ℝ) (hS : S.HasIntegrableScores)
    (hb : ∀ P : D, Integrable b (P.val : Measure Ω)) (P : D) :
    (S.affine a b).truthfulScore P =
      a * S.truthfulScore P + ∫ y, b y ∂(P.val : Measure Ω) :=
  S.truthfulScore_affine a b hS hb P

example (a : ℝ) (b : Ω → ℝ) (hS : S.HasIntegrableScores)
    (hb : ∀ P : D, Integrable b (P.val : Measure Ω)) (P Q : D) :
    (S.affine a b).regret P Q = a * S.regret P Q :=
  S.regret_affine a b hS hb P Q

example (hS : S.IsProper) (a : ℝ) (b : Ω → ℝ) (ha : 0 < a)
    (hb : ∀ P : D, Integrable b (P.val : Measure Ω)) : (S.affine a b).IsProper :=
  hS.affine a b ha hb

example (hS : S.IsStrictlyProper) (a : ℝ) (b : Ω → ℝ) (ha : 0 < a)
    (hb : ∀ P : D, Integrable b (P.val : Measure Ω)) : (S.affine a b).IsStrictlyProper :=
  hS.affine a b ha hb

example (b : Ω → ℝ) (hS : S.HasIntegrableScores)
    (hb : ∀ P : D, Integrable b (P.val : Measure Ω)) (P Q : D) :
    (S.affine 0 b).regret P Q = 0 := by
  rw [S.regret_affine 0 b hS hb P Q, zero_mul]

end MathEconLibTest.ScoringRuleContract
