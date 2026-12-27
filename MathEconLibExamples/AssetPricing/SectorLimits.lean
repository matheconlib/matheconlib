/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Choice.Maximizers
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# A target-return frontier with a credit line and a sector mandate

A unit budget holds risky sectors x and y, and cash 1 − x − y. Excess means are
one and two. The sectors have zero covariance and variances one and v > 0.
Risky holdings must be nonnegative. Cash may fall to −B and y may not exceed U.
At target r the first position is r − 2y, so one scalar describes the entire budget.
This example takes moments as inputs. Borrowing and saving use the same rate.
-/

@[expose] public section

namespace MathEconLibExamples.SectorLimits

open MathEconLib MathEconLib.Preferences

/-- Eligible second-sector positions after eliminating the first position. -/
def feasible (B U r : ℝ) : Set ℝ :=
  {y | 0 ≤ r - 2 * y ∧ 0 ≤ y ∧ -B ≤ 1 - (r - 2 * y) - y ∧ y ≤ U}

/-- The credit line imposes a lower bound because y has the higher mean. -/
theorem interval (B U r y : ℝ) :
    y ∈ feasible B U r ↔ max 0 (r - (1 + B)) ≤ y ∧ y ≤ min U (r / 2) := by
  simp only [feasible, Set.mem_ofPred_eq, max_le_iff, le_min_iff]
  constructor
  · rintro ⟨h, g, k, j⟩
    exact ⟨⟨g, by linarith⟩, j, by linarith⟩
  · rintro ⟨⟨g, k⟩, j, h⟩
    exact ⟨by linarith, g, by linarith, j⟩

variable {B U r v : ℝ}

/-- Sharp maximum excess return, with the endpoints included. -/
theorem target_iff (hU : 0 ≤ U) :
    (feasible B U r).Nonempty ↔ 0 ≤ r ∧ r ≤ min (2 * (1 + B)) (1 + B + U) := by
  rw [le_min_iff]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨⟨a, b⟩, c, d⟩ := (by simpa only [interval, max_le_iff, le_min_iff] using hy :
      (0 ≤ y ∧ r - (1 + B) ≤ y) ∧ y ≤ U ∧ y ≤ r / 2)
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨a, b, c⟩
    refine ⟨max 0 (r - (1 + B)), (interval ..).2 ⟨le_rfl, ?_⟩⟩
    rw [le_min_iff, max_le_iff, max_le_iff]
    exact ⟨⟨hU, by linarith⟩, by linarith, by linarith⟩

/-- Variance at the specified mean. -/
def risk (v r y : ℝ) : ℝ := (r - 2 * y) ^ 2 + v * y ^ 2

/-- Second-sector demand without either policy restriction. -/
noncomputable def free (v r : ℝ) : ℝ := 2 * r / (4 + v)

/-- The constrained optimizer clips unconstrained demand to the feasible interval. -/
noncomputable def best (v B U r : ℝ) : ℝ :=
  max (max 0 (r - (1 + B))) (min (free v r) (min U (r / 2)))

/-- Exact risk cost of a displacement from unconstrained demand. -/
theorem penalty (hv : 0 < v) (r y : ℝ) :
    risk v r y - risk v r (free v r) = (4 + v) * (y - free v r) ^ 2 := by
  have he : (4 + v) * free v r = 2 * r :=
    mul_div_cancel₀ _ (by linarith : 4 + v ≠ 0)
  unfold risk
  linarith only [congrArg (fun z ↦ 2 * (y - free v r) * z) he]

/-- The clipped holding is feasible at every attainable target. -/
theorem best_mem (v : ℝ) (h : (feasible B U r).Nonempty) :
    best v B U r ∈ feasible B U r := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨a, b⟩ := (interval ..).mp hy
  exact (interval ..).2 ⟨le_max_left _ _, max_le (a.trans b) (min_le_right _ _)⟩

/-- A feasible deviation pays at least its squared distance times curvature. -/
theorem growth (hv : 0 < v) {y : ℝ} (hy : y ∈ feasible B U r) :
    (4 + v) * (y - best v B U r) ^ 2 ≤ risk v r y - risk v r (best v B U r) := by
  have h : 0 ≤ (best v B U r - free v r) * (y - best v B U r) := by
    obtain ⟨a, b⟩ := (interval ..).mp hy
    unfold best
    rcases le_total (free v r) (min U (r / 2)) with hl | hl
    · rw [min_eq_left hl]
      rcases le_total (free v r) (max 0 (r - (1 + B))) with he | he
      · rw [max_eq_left he]
        exact mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr a)
      · rw [max_eq_right he, sub_self, zero_mul]
    · rw [min_eq_right hl, max_eq_right (a.trans b)]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hl) (sub_nonpos.mpr b)
  linarith only [penalty hv r y, penalty hv r (best v B U r),
    mul_nonneg (by linarith : 0 ≤ 4 + v) h]

/-- The choice correspondence is a singleton whenever the target is feasible. -/
theorem unique (hv : 0 < v) (h : (feasible B U r).Nonempty) :
    Choice.maximizers (Preference.ofUtility (fun y ↦ -risk v r y)) (feasible B U r) =
      {best v B U r} := by
  ext y
  rw [Choice.mem_maximizers_ofUtility, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hy, ho⟩
    have he : -risk v r (best v B U r) ≤ -risk v r y := ho (best_mem v h)
    by_contra hn
    have hp := mul_pos (by linarith : 0 < 4 + v) (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
    linarith only [he, hp, growth hv hy]
  · rintro rfl
    refine ⟨best_mem v h, fun y hy ↦ neg_le_neg ?_⟩
    exact sub_nonneg.mp ((mul_nonneg (by linarith : 0 ≤ 4 + v)
      (sq_nonneg _)).trans (growth hv hy))

/-- The exact variance premium separates into a borrowing shortfall and a sector
excess. At a feasible target at most one of the two positive parts is nonzero. -/
theorem policy_cost (hv : 0 < v) (h : (feasible B U r).Nonempty) :
    risk v r (best v B U r) - risk v r (free v r) =
      (4 + v) * (max (r - (1 + B) - free v r) 0 ^ 2 + max (free v r - U) 0 ^ 2) := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨h₁, h₂⟩ := (interval ..).mp hy
  have hlo := max_le_iff.mp h₁
  have hhi := le_min_iff.mp h₂
  have hr : 0 ≤ r := by linarith
  have hp : 0 ≤ free v r := div_nonneg (by linarith) (by linarith)
  have hu : free v r ≤ r / 2 := by
    unfold free
    apply (div_le_iff₀ (by linarith : 0 < 4 + v)).2
    linarith [mul_nonneg hv.le hr]
  rw [penalty hv, best, min_left_comm, min_eq_left hu]
  rcases le_total (free v r) U with ha | ha
  · rw [min_eq_right ha, max_eq_right (sub_nonpos.mpr ha)]
    rcases le_total (r - (1 + B)) (free v r) with hb | hb
    · rw [max_eq_right (max_le hp hb), max_eq_right (sub_nonpos.mpr hb)]
      ring
    · rw [max_eq_right (hp.trans hb), max_eq_left hb, max_eq_left (sub_nonneg.mpr hb)]
      ring
  · rw [min_eq_left ha, max_eq_right (h₁.trans hhi.1),
      max_eq_right (sub_nonpos.mpr (hlo.2.trans (hhi.1.trans ha))),
      max_eq_left (sub_nonneg.mpr ha)]
    ring

/-- A quarter-unit credit line and half-unit sector cap permit a target of 7/4.
Tightening either limit by any positive amount makes that target infeasible. -/
theorem joint_boundary :
    (feasible (1 / 4) (1 / 2) (7 / 4)).Nonempty ∧
    ∀ ε : ℝ, 0 < ε →
      ¬ (feasible (1 / 4 - ε) (1 / 2) (7 / 4)).Nonempty ∧
      ¬ (feasible (1 / 4) (1 / 2 - ε) (7 / 4)).Nonempty := by
  refine ⟨⟨1 / 2, by norm_num [feasible]⟩, fun ε he ↦ ?_⟩
  constructor <;> rintro ⟨y, hy⟩ <;> obtain ⟨_, _, h₁, h₂⟩ := hy <;> linarith

end MathEconLibExamples.SectorLimits
