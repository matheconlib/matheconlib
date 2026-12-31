/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.ForMathlib.Order.WeightedIntervalRelaxation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Candidate-effect calibration under finite weak-IV moments

The finite model has reported reduced-form moments m_i, first-stage rows v_i,
one shared nuisance intercept c and a fixed proposed effect β. The imposed
equations are m_i = c + β v_i + e_i, with |e_i| ≤ r_i + λ s_i. These are
deterministic moment restrictions, not a confidence procedure or an IV
identification claim without the stated model.

The candidate-specific minimum calibration can be computed from pair
contrasts of d_i = m_i - β v_i. In particular v_i may all vanish: no Wald
ratio is formed. A heterogeneous error example requires radius 5/4,
while a zero-stage two-observation example requires radius 1 for every β.
The latter has infeasible data at zero error even though neither observation
alone rules out any candidate.

This is a weighted finite shared-intercept specialization, distinct from
MEL #1475 unconditional instrumental moments, Tetsuya Kaji's general target
sensitivity sets (#1747) and two-contrast sampling regions (#1718), and
Victor H. Aguiar's uniform-radius DiD companion (#1327).
-/

@[expose] public noncomputable section

open MathEconLib.ForMathlib.WeightedIntervalRelaxation

namespace MathEconLibExamples.Econometrics.WeakIVRadius

variable {I : Type*}

/-- Fixed-effect residual observations without dividing by the first stage. -/
def candidateResidual (m v : I → ℝ) (β : ℝ) : I → ℝ := fun i => m i - β * v i

/-- The candidate is compatible when one nuisance intercept fits all moment boxes. -/
def candidateCompatible (m v r s : I → ℝ) (β ρ : ℝ) : Prop :=
  Feasible (candidateResidual m v β) r s ρ

/-- Connect the residual definition to the actual affine moment equations. -/
theorem candidateCompatible_iff_structural (m v r s : I → ℝ) (β ρ : ℝ) :
    candidateCompatible m v r s β ρ ↔
      0 ≤ ρ ∧ ∃ c : ℝ, ∀ i, |m i - (c + β * v i)| ≤ r i + ρ * s i := by
  unfold candidateCompatible Feasible candidateResidual
  constructor
  · rintro ⟨h0, c, hc⟩
    refine ⟨h0, c, fun i => ?_⟩
    rw [show m i - (c + β * v i) = m i - β * v i - c by ring]
    exact hc i
  · rintro ⟨h0, c, hc⟩
    refine ⟨h0, c, fun i => ?_⟩
    rw [show m i - β * v i - c = m i - (c + β * v i) by ring]
    exact hc i

/-- Exact feasible-radius threshold for a fixed effect in the finite moment model. -/
theorem candidateCompatible_iff_radius [Fintype I] (m v r s : I → ℝ)
    (hs : ∀ i, 0 < s i) (β ρ : ℝ) :
    candidateCompatible m v r s β ρ ↔
      requiredRadius (candidateResidual m v β) r s ≤ ρ :=
  feasible_iff_requiredRadius_le _ _ _ hs ρ

/-- At the threshold the stated affine model has an attaining intercept. -/
theorem candidate_minimum_attained [Fintype I] (m v r s : I → ℝ)
    (hs : ∀ i, 0 < s i) (β : ℝ) :
    IsLeast {ρ : ℝ | candidateCompatible m v r s β ρ}
      (requiredRadius (candidateResidual m v β) r s) :=
  requiredRadius_isLeast _ _ _ hs

/-- A single moment with a nonnegative base error needs no relaxation. -/
theorem singleton_candidate_radius (m v : Fin 1 → ℝ) (β : ℝ) :
    requiredRadius (candidateResidual m v β) (fun _ => 0) (fun _ => 1) = 0 :=
  requiredRadius_eq_zero_of_subsingleton _ _ _ (fun _ => le_rfl) (fun _ => zero_lt_one)

/-- Three heterogeneous observations, with residuals 0, 2, 5 at candidate 1. -/
def heterogeneousMoments (i : Fin 3) : ℝ :=
  if i = 0 then 0 else if i = 1 then 3 else 5

def heterogeneousStage (i : Fin 3) : ℝ := if i = 1 then 1 else 0

def heterogeneousBase (i : Fin 3) : ℝ := if i = 1 then 1 else 0

def heterogeneousScale (i : Fin 3) : ℝ :=
  if i = 0 then 1 else if i = 1 then 2 else 3

theorem heterogeneousScale_pos (i : Fin 3) : 0 < heterogeneousScale i := by
  fin_cases i <;> norm_num [heterogeneousScale]

/-- Exact weighted calibration radius: rows 0 and 2 give discrepancy 5/4. -/
theorem heterogeneous_radius :
    requiredRadius (candidateResidual heterogeneousMoments heterogeneousStage 1)
      heterogeneousBase heterogeneousScale = 5 / 4 := by
  apply le_antisymm
  · apply (requiredRadius_le_iff _ _ _ _).mpr
    refine ⟨by norm_num, ?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [pairGap, candidateResidual, heterogeneousMoments,
        heterogeneousStage, heterogeneousBase, heterogeneousScale]
  · have h := pairGap_le_requiredRadius
      (candidateResidual heterogeneousMoments heterogeneousStage 1)
      heterogeneousBase heterogeneousScale (0 : Fin 3) 2
    norm_num [pairGap, candidateResidual, heterogeneousMoments,
      heterogeneousStage, heterogeneousBase, heterogeneousScale] at h
    exact h

/-- The separating pair is attained: a common intercept of 5/4 fits every row. -/
theorem heterogeneous_witness :
    ∀ i, |heterogeneousMoments i - (5 / 4 + 1 * heterogeneousStage i)| ≤
      heterogeneousBase i + (5 / 4) * heterogeneousScale i := by
  intro i
  fin_cases i <;> norm_num [heterogeneousMoments, heterogeneousStage,
    heterogeneousBase, heterogeneousScale]

/-- All smaller radii are ruled out and all larger radii are feasible. -/
theorem heterogeneous_threshold (ρ : ℝ) :
    candidateCompatible heterogeneousMoments heterogeneousStage
      heterogeneousBase heterogeneousScale 1 ρ ↔ 5 / 4 ≤ ρ := by
  rw [candidateCompatible_iff_radius _ _ _ _ heterogeneousScale_pos, heterogeneous_radius]

/-- Two reduced-form moments 0 and 2 with a vanishing first stage. -/
def zeroStageMoments (i : Fin 2) : ℝ := if i = 0 then 0 else 2

/-- Every proposed slope has radius exactly 1 when the first-stage rows are zero. -/
theorem zero_stage_radius (β : ℝ) :
    requiredRadius (candidateResidual zeroStageMoments (fun _ => 0) β)
      (fun _ => 0) (fun _ => 1) = 1 := by
  apply le_antisymm
  · apply (requiredRadius_le_iff _ _ _ _).mpr
    refine ⟨by norm_num, ?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [pairGap, candidateResidual, zeroStageMoments]
  · have h := pairGap_le_requiredRadius
      (candidateResidual zeroStageMoments (fun _ => 0) β)
      (fun _ => 0) (fun _ => 1) (0 : Fin 2) 1
    norm_num [pairGap, candidateResidual, zeroStageMoments] at h
    exact h

/-- With no first stage, the failure at small radius concerns model fit, not β. -/
theorem zero_stage_threshold (β ρ : ℝ) :
    candidateCompatible zeroStageMoments (fun _ => 0)
      (fun _ => 0) (fun _ => 1) β ρ ↔ 1 ≤ ρ := by
  rw [candidateCompatible_iff_radius _ _ _ _ (fun _ => zero_lt_one), zero_stage_radius]

/-- Intercept one attains the threshold for the zero-stage example. -/
theorem zero_stage_witness (β : ℝ) :
    ∀ i : Fin 2, |zeroStageMoments i - (1 + β * 0)| ≤ 1 := by
  intro i
  fin_cases i <;> norm_num [zeroStageMoments]

/-- If both relaxation scales vanish, no finite increase repairs the inconsistency. -/
theorem zero_scale_failure (β ρ : ℝ) :
    ¬candidateCompatible zeroStageMoments (fun _ => 0)
      (fun _ => 0) (fun _ => 0) β ρ := by
  exact no_relaxation_of_zero_pair
    (candidateResidual zeroStageMoments (fun _ => 0) β)
    (fun _ => 0) (fun _ => 0) (0 : Fin 2) 1 rfl rfl
    (by norm_num [candidateResidual, zeroStageMoments]) ρ

end MathEconLibExamples.Econometrics.WeakIVRadius
