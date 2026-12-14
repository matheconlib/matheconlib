/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ScoringRule.Basic
import Mathlib.Tactic.Ring

/-!
# Positive affine invariance of scoring rules

Adding an outcome-only integrable offset and multiplying by a positive constant preserves
propriety and strict propriety. The expectation and regret formulas hold for every real scale.
The all-pairs integrability guard is retained throughout.

See Gneiting and Raftery (2007), §2, and the design in MathEconLib #495.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace MathEconLib.ScoringRule

variable {Ω : Type*} [MeasurableSpace Ω] {D : Set (ProbabilityMeasure Ω)}
    (S : ScoringRule D)

/-- Scale every reward by a common constant and add a report-independent outcome offset. -/
def affine (a : ℝ) (b : Ω → ℝ) : ScoringRule D :=
  fun Q y ↦ a * S Q y + b y

/-- Evaluation of the affine transformation. -/
@[simp] theorem affine_apply (a : ℝ) (b : Ω → ℝ) (Q : D) (y : Ω) :
    S.affine a b Q y = a * S Q y + b y := rfl

/-- Affine transformations preserve all-pairs integrability, with no sign restriction. -/
theorem hasIntegrableScores_affine (a : ℝ) (b : Ω → ℝ)
    (hS : S.HasIntegrableScores) (hb : ∀ P : D, Integrable b (P.val : Measure Ω)) :
    (S.affine a b).HasIntegrableScores := by
  intro P Q
  exact ((hS P Q).const_mul a).add (hb P)

/-- Expected reward transforms affinely when both the score and the offset are integrable. -/
theorem expectedScore_affine (a : ℝ) (b : Ω → ℝ)
    (hS : S.HasIntegrableScores) (hb : ∀ P : D, Integrable b (P.val : Measure Ω))
    (P Q : D) :
    (S.affine a b).expectedScore P Q =
      a * S.expectedScore P Q + ∫ y, b y ∂(P.val : Measure Ω) := by
  change (∫ y, a * S Q y + b y ∂(P.val : Measure Ω)) =
    a * (∫ y, S Q y ∂(P.val : Measure Ω)) + ∫ y, b y ∂(P.val : Measure Ω)
  rw [integral_add ((hS P Q).const_mul a) (hb P), integral_const_mul]

/-- Truthful expected reward transforms with the same scale and offset. -/
theorem truthfulScore_affine (a : ℝ) (b : Ω → ℝ)
    (hS : S.HasIntegrableScores) (hb : ∀ P : D, Integrable b (P.val : Measure Ω))
    (P : D) :
    (S.affine a b).truthfulScore P =
      a * S.truthfulScore P + ∫ y, b y ∂(P.val : Measure Ω) :=
  S.expectedScore_affine a b hS hb P P

/-- The report-independent offset cancels out of regret. -/
theorem regret_affine (a : ℝ) (b : Ω → ℝ)
    (hS : S.HasIntegrableScores) (hb : ∀ P : D, Integrable b (P.val : Measure Ω))
    (P Q : D) : (S.affine a b).regret P Q = a * S.regret P Q := by
  rw [regret, S.truthfulScore_affine a b hS hb P, S.expectedScore_affine a b hS hb P Q,
    regret]
  ring

/-- A positive affine transformation of a proper scoring rule is proper. -/
theorem IsProper.affine {S : ScoringRule D} (hS : S.IsProper) (a : ℝ) (b : Ω → ℝ)
    (ha : 0 < a) (hb : ∀ P : D, Integrable b (P.val : Measure Ω)) :
    (S.affine a b).IsProper := by
  refine (S.affine a b).isProper_iff.mpr
    ⟨S.hasIntegrableScores_affine a b hS.integrable hb, ?_⟩
  intro P Q
  rw [S.expectedScore_affine a b hS.integrable hb P Q,
    S.truthfulScore_affine a b hS.integrable hb P]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (hS.expectedScore_le P Q) ha.le) _

/-- A positive affine transformation of a strictly proper scoring rule is strictly proper. -/
theorem IsStrictlyProper.affine {S : ScoringRule D} (hS : S.IsStrictlyProper)
    (a : ℝ) (b : Ω → ℝ) (ha : 0 < a)
    (hb : ∀ P : D, Integrable b (P.val : Measure Ω)) :
    (S.affine a b).IsStrictlyProper := by
  refine ⟨hS.toIsProper.affine a b ha hb, ?_⟩
  intro P Q hn
  rw [S.expectedScore_affine a b hS.toIsProper.integrable hb P Q,
    S.truthfulScore_affine a b hS.toIsProper.integrable hb P]
  exact add_lt_add_right (mul_lt_mul_of_pos_left (hS.expectedScore_lt P Q hn) ha) _

end MathEconLib.ScoringRule
