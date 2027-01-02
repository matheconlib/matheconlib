/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.ConditionalExpect
import MathEconLib.Probability.FinDist.ConditionalProjection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Quadratic decisions and the value of refined information

A finite prior and deterministic report induce conditional mean payoffs via the
native totalized conditional distribution. With unrestricted real exposure and
the same positive quadratic curvature before and after information, refining a
report raises optimal expected score by the expected squared change in conditional
means, divided by twice the curvature. This is the scalar common-curvature model,
not a theorem about report-dependent covariance matrices or constrained portfolios.

The exact policy-loss identity is stronger than monotonicity under refinement.
Null report cells contribute zero, so no positivity assumption on their masses
is needed. Classical conditional-expectation orthogonality is the mathematical
mechanism, not a novelty claim. The result is distinct from robust APT minimax
radii, which do not assume a probability law.
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability

namespace MathEconLib.Decision.QuadraticInformation

variable {Ω R F : Type*} [Fintype Ω] [DecidableEq R] [DecidableEq F]

/-- Conditional mean payoff after a finite deterministic report, using the native
fallback on null fibers. -/
def reportMean (d : FinDist Ω) (signal : Ω → R) (X : Ω → ℝ) (r : R) : ℝ :=
  (d.conditionalOnOrSelf {ω | signal ω = r}).expect X

/-- Expected return net of a common quadratic exposure cost. -/
def score (d : FinDist Ω) (signal : Ω → R) (X : Ω → ℝ) (γ : ℝ)
    (a : R → ℝ) : ℝ :=
  d.expect (fun ω => a (signal ω) * X ω - γ / 2 * (a (signal ω)) ^ 2)

/-- Unrestricted scalar exposure selected after the report. -/
def optimalExposure (d : FinDist Ω) (signal : Ω → R) (X : Ω → ℝ) (γ : ℝ)
    (r : R) : ℝ :=
  reportMean d signal X r / γ

/-- Any report-based multiplier is orthogonal to the payoff prediction error.
This uses the native event-weighted conditional identity even on null fibers. -/
theorem expect_mul_reportMean (d : FinDist Ω) (signal : Ω → R)
    (X : Ω → ℝ) (a : R → ℝ) :
    d.expect (fun ω => a (signal ω) * X ω) =
      d.expect (fun ω => a (signal ω) * reportMean d signal X (signal ω)) :=
  (d.isFiberMean_conditionalOnOrSelf signal X).expect_mul_eq a

private theorem score_mean (d : FinDist Ω) (signal : Ω → R) (X : Ω → ℝ)
    (γ : ℝ) (a : R → ℝ) :
    score d signal X γ a =
      d.expect (fun ω => a (signal ω) * reportMean d signal X (signal ω) -
        γ / 2 * (a (signal ω)) ^ 2) := by
  unfold score
  rw [FinDist.expect_sub, FinDist.expect_sub, expect_mul_reportMean d signal X a]

/-- The actual loss of any report-dependent exposure is exactly its squared
distance from the conditional-mean exposure, priced by the common curvature. -/
theorem policy_loss_eq (d : FinDist Ω) (signal : Ω → R) (X : Ω → ℝ)
    {γ : ℝ} (hγ : 0 < γ) (a : R → ℝ) :
    score d signal X γ (optimalExposure d signal X γ) - score d signal X γ a =
      γ / 2 * d.expect (fun ω => (optimalExposure d signal X γ (signal ω) -
        a (signal ω)) ^ 2) := by
  rw [score_mean, score_mean, ← FinDist.expect_sub]
  simp only [FinDist.expect_eq_sum, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  simp only [optimalExposure]
  field_simp [ne_of_gt hγ]
  ring

/-- Unrestricted conditional-mean exposure attains the optimum. -/
theorem score_le_optimal (d : FinDist Ω) (signal : Ω → R) (X : Ω → ℝ)
    {γ : ℝ} (hγ : 0 < γ) (a : R → ℝ) :
    score d signal X γ a ≤ score d signal X γ (optimalExposure d signal X γ) := by
  have h := policy_loss_eq d signal X hγ a
  have hE := d.expect_nonneg (fun ω => (optimalExposure d signal X γ (signal ω) -
    a (signal ω)) ^ 2) (fun ω => sq_nonneg _)
  apply sub_nonneg.mp
  rw [h]
  exact mul_nonneg (by positivity) hE

private theorem optimal_score (d : FinDist Ω) (signal : Ω → R) (X : Ω → ℝ)
    {γ : ℝ} (hγ : 0 < γ) :
    score d signal X γ (optimalExposure d signal X γ) =
      (1 / (2 * γ)) * d.expect (fun ω ↦ reportMean d signal X (signal ω) ^ 2) := by
  rw [score_mean, ← smul_eq_mul, ← FinDist.expect_smul]
  congr 1
  funext ω
  simp only [Pi.smul_apply, smul_eq_mul, optimalExposure]
  field_simp [hγ.ne']
  ring

/-- Exact value of deterministic refinement in the common-curvature scalar
model. The coarse exposure is a feasible fine-report policy. -/
theorem refinement_gain_eq (d : FinDist Ω) (fine : Ω → F) (coarse : Ω → R)
    (g : F → R) (h : ∀ ω, coarse ω = g (fine ω)) (X : Ω → ℝ)
    {γ : ℝ} (hγ : 0 < γ) :
    score d fine X γ (optimalExposure d fine X γ) -
      score d coarse X γ (optimalExposure d coarse X γ) =
      (1 / (2 * γ)) * d.expect (fun ω =>
        (reportMean d fine X (fine ω) - reportMean d coarse X (coarse ω)) ^ 2) := by
  rw [show coarse = g ∘ fine from funext h, optimal_score d _ X hγ, optimal_score d _ X hγ,
    ← mul_sub]
  exact congrArg ((1 / (2 * γ)) * ·) ((d.isFiberMean_conditionalOnOrSelf fine X).refinement_gap_eq
    g (d.isFiberMean_conditionalOnOrSelf (g ∘ fine) X))

/-- An information fee is worth paying exactly up to the mean-square gain
divided by twice the curvature. -/
theorem worth_fee_iff (d : FinDist Ω) (fine : Ω → F) (coarse : Ω → R)
    (g : F → R) (h : ∀ ω, coarse ω = g (fine ω)) (X : Ω → ℝ)
    {γ : ℝ} (hγ : 0 < γ) (fee : ℝ) :
    score d coarse X γ (optimalExposure d coarse X γ) ≤
      score d fine X γ (optimalExposure d fine X γ) - fee ↔
      fee ≤ (1 / (2 * γ)) * d.expect (fun ω =>
        (reportMean d fine X (fine ω) - reportMean d coarse X (coarse ω)) ^ 2) := by
  constructor <;> intro hp <;> linarith only [refinement_gain_eq d fine coarse g h X hγ,hp]

/-- Information is worthless exactly when the refined and coarse means agree
on the positive-probability state support. -/
theorem refinement_zero_iff (d : FinDist Ω) (fine : Ω → F) (coarse : Ω → R)
    (g : F → R) (h : ∀ ω, coarse ω = g (fine ω)) (X : Ω → ℝ)
    {γ : ℝ} (hγ : 0 < γ) :
    score d fine X γ (optimalExposure d fine X γ) =
      score d coarse X γ (optimalExposure d coarse X γ) ↔
      ∀ ω, 0 < d.pmf ω → reportMean d fine X (fine ω) = reportMean d coarse X (coarse ω) := by
  have hc : (1 / (2 * γ) : ℝ) ≠ 0 := by positivity
  rw [show coarse = g ∘ fine from funext h, optimal_score d _ X hγ, optimal_score d _ X hγ,
    mul_right_inj' hc]
  exact (d.isFiberMean_conditionalOnOrSelf fine X).refinement_gap_eq_zero_iff g
    (d.isFiberMean_conditionalOnOrSelf (g ∘ fine) X)

end MathEconLib.Decision.QuadraticInformation
