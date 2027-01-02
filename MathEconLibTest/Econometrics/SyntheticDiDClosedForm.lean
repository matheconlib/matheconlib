/-
Copyright (c) 2026 Victor H. Aguiar, Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar, Tetsuya Kaji
-/
module

import MathEconLibExamples.Econometrics.SyntheticDiD.Bounds
import MathEconLibExamples.Econometrics.SyntheticDiD.SmallSystem
import MathEconLibExamples.Econometrics.SyntheticDiD.Cancellation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Solver, donor-pool, and reusable prediction witnesses

The two donors have opposite pre paths. Holding the treated row and donor
penalty fixed, vary only the donor post outcomes. At zero both fits are
interior. At two the time fit must put all mass on the first date.
Additional witnesses exercise donor-pool compatibility, the small-system solver,
and reuse of affine residual moments across target scores.
-/

set_option linter.privateModule false
open MathEconLib.Probability MathEconLib.Examples.Econometrics.SyntheticDiD

namespace MathEconLibTest.Econometrics.SyntheticDiDClosedForm

noncomputable section

private def panel (z : ℝ) : Panel (Fin 2) Unit (Fin 2) Unit
  | .inl c, .inl t => ![![1, -1], ![-1, 1]] c t
  | .inl c, .inr _ => ![z, -z] c
  | .inr _, .inl t => ![1, -1] t
  | .inr _, .inr _ => 3

private def w : FinDist (Fin 2) :=
  ⟨![3/4, 1/4], by intro i; fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_succ]⟩

private def only : FinDist Unit := FinDist.pure ()

@[local simp] private theorem w_apply (i : Fin 2) : w i = ![(3:ℝ)/4, 1/4] i := rfl

private theorem donor_fit (z : ℝ) : unitFit only (panel z) 4 w 0 := by
  apply isFit_of_support_kkt _ _ (by norm_num) _ _ 2
  · norm_num [panel, only, FinDist.expect, FinDist.pure, Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> norm_num [panel, only, FinDist.expect, FinDist.pure, Fin.sum_univ_succ]
  · intro i _
    fin_cases i <;> norm_num [panel, only, FinDist.expect, FinDist.pure, Fin.sum_univ_succ]

private def both : FinDist (Fin 2) :=
  ⟨![1/2, 1/2], by intro i; fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_succ]⟩

@[local simp] private theorem both_apply (i : Fin 2) : both i = ![(1:ℝ)/2, 1/2] i := rfl

example : contrast w only both only (panel 0) = 3 := by
  have ht : timeFit only (panel 0) 0 both 0 := by
    apply isFit_of_support_kkt _ _ (by norm_num) _ _ 0
    · norm_num [panel, only, FinDist.expect, FinDist.pure, Fin.sum_univ_succ]
    · intro t
      fin_cases t <;> norm_num [panel, only, FinDist.expect, FinDist.pure, Fin.sum_univ_succ]
    · intro t _
      fin_cases t <;> norm_num [panel, only, FinDist.expect, FinDist.pure, Fin.sum_univ_succ]
  rw [contrast_eq_timeRegressionEffect_of_interior w only both only (panel 0)
    (by norm_num) (donor_fit 0) ht (by intro i; fin_cases i <;> norm_num)
    (by intro t; fin_cases t <;> norm_num)]
  norm_num [timeRegressionEffect, panel, only, FinDist.expect, FinDist.pure, Fin.sum_univ_succ]

private def first : FinDist (Fin 2) := FinDist.pure 0

@[local simp] private theorem first_apply (i : Fin 2) : first i = if 0 = i then 1 else 0 := rfl

/-- The shortcut alone would report two. The actual synthetic DiD estimate is 3/2. -/
example : unitFit only (panel 2) 4 w 0 ∧ timeFit only (panel 2) 0 first 0 ∧
    timeRegressionEffect only first only (panel 2) 0 = 2 ∧
    contrast w only first only (panel 2) = 3/2 := by
  refine ⟨donor_fit 2, ?_, ?_, ?_⟩
  · apply isFit_of_support_kkt _ _ (by norm_num) _ _ (-2)
    · norm_num [panel, only, FinDist.expect, FinDist.pure, Fin.sum_univ_succ]
    · intro t
      fin_cases t <;> norm_num [panel, only, FinDist.expect, FinDist.pure, Fin.sum_univ_succ]
    · intro t h
      fin_cases t <;> norm_num [panel, only, FinDist.expect, FinDist.pure,
        Fin.sum_univ_succ] at *
  · norm_num [timeRegressionEffect, only, panel, FinDist.expect, FinDist.pure,
      Fin.sum_univ_succ]
  · norm_num [contrast, only, panel, FinDist.expect, FinDist.pure, Fin.sum_univ_succ]

/- The donor-pool and small-system witnesses below are adapted from Jingyuan Li’s
review of PR #1371: https://github.com/matheconlib/matheconlib/pull/1371#pullrequestreview-6520357995. -/

/-- Flat pre periods. The two controls end at 1 and 3, the treated unit at 4. -/
private def flat : Panel (Fin 2) Unit (Fin 3) Unit
  | .inl _, .inl _ => 0
  | .inl c, .inr _ => ![1, 3] c
  | .inr _, .inl _ => 0
  | .inr _, .inr _ => 4

/-- Two single-donor pools. -/
private def pool (k : Bool) : Unit → Fin 2 := fun _ => if k then 0 else 1

private theorem pool_estimates (k : Bool) :
    estimates only only (restrictDonors (pool k) flat) 0 0 = {if k then 3 else 1} := by
  have h (w : FinDist Unit) (l : FinDist (Fin 3)) :
      contrast w only l only (restrictDonors (pool k) flat) = if k then 3 else 1 := by
    cases k <;> norm_num [contrast, restrictDonors, flat, pool, only, FinDist.expect_const,
      FinDist.expect_pure]
  ext θ
  constructor
  · rintro ⟨w, l, _, _, _, _, rfl⟩
    exact h w l
  · rintro rfl
    obtain ⟨x, w, l, a, b, hw, hl, hx⟩ :=
      estimates_nonempty only only (restrictDonors (pool k) flat) 0 0
    exact ⟨w, l, a, b, hw, hl, h w l⟩

-- The pools disagree by two, so a common effect needs a drift tolerance of at least one.
example (δ : ℝ) :
    (donorPoolEffects pool only only flat (fun _ => 0) (fun _ => 0) (fun _ => δ)).Nonempty ↔
      1 ≤ δ := by
  have lower : IsLeast (pooledEstimates pool only only flat (fun _ => 0) (fun _ => 0)) 1 := by
    refine ⟨⟨false, by simp [pool_estimates]⟩, ?_⟩
    rintro x ⟨k, hx⟩
    rw [pool_estimates, Set.mem_singleton_iff] at hx
    cases k <;> norm_num [hx]
  have upper : IsGreatest (pooledEstimates pool only only flat (fun _ => 0) (fun _ => 0)) 3 := by
    refine ⟨⟨true, by simp [pool_estimates]⟩, ?_⟩
    rintro x ⟨k, hx⟩
    rw [pool_estimates, Set.mem_singleton_iff] at hx
    cases k <;> norm_num [hx]
  rw [donorPools_compatible_iff _ _ _ _ _ _ δ 1 3 lower upper]
  norm_num

-- The small system certifies the fit with weights 7/10 and 3/10.
example : ∃ w : FinDist (Fin 2), w.pmf 0 = 7 / 10 ∧
    IsFit (fun i => ![![(1 : ℝ), -1], ![-1, 1]] i) ![1 / 2, -1 / 2] 1 w 0 := by
  have h := exists_fit_of_smallSystem (fun i => ![![(1 : ℝ), -1], ![-1, 1]] i)
    ![1 / 2, -1 / 2] (fun _ => 0) Finset.univ Finset.univ_nonempty (r := 1) one_pos
    ![1 / 10, -1 / 10]
    (by intro i; fin_cases i <;> norm_num [Fin.sum_univ_two])
    (by norm_num [Fin.sum_univ_two])
    (by intro j; fin_cases j <;> norm_num [Fin.sum_univ_two])
    (by intro i _; fin_cases i <;> norm_num [supportScore, Fin.sum_univ_two])
    (by intro i hi; exact absurd (Finset.mem_univ i) hi)
    (by intro j; fin_cases j <;> norm_num [Fin.sum_univ_two])
  obtain ⟨w, hon, _, hfit⟩ := h
  refine ⟨w, ?_, hfit⟩
  rw [hon 0 (Finset.mem_univ _)]
  norm_num [supportScore, Fin.sum_univ_two]

/-- Affine scores remain feasible throughout the target interval. -/
private def affineWeights (q : ℝ) (hq : q ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    FinDist (Fin 2) := by
  refine ⟨(fun c ↦ 1 / 2 + ![(1 : ℝ), -1] c * q), ?_, ?_⟩
  · intro c
    have h := affine_score_nonneg (1 / 2) (fun c (_ : Unit) ↦ ![(1 : ℝ), -1] c)
      (fun _ ↦ q) (fun _ ↦ -1) (fun _ ↦ 1)
      (by intro c j; fin_cases c <;> norm_num)
      (by intro c j; fin_cases c <;> norm_num)
      (by simp only [Fintype.sum_unique, neg_mul, one_mul]
          rw [min_def]
          split_ifs <;> linarith [hq.1, hq.2]) c
    simpa using h
  · norm_num [Fin.sum_univ_two]
    ring

/-- The same residual moments give the correction for every feasible target score. -/
example (q : ℝ) (hq : q ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    contrast (affineWeights q hq) only first only (panel 2) = 2 - 2 * q := by
  have ht : timeFit only (panel 2) 0 first 0 := by
    apply isFit_of_support_kkt _ _ (by norm_num) _ _ (-2)
    · norm_num [panel, only, FinDist.expect, FinDist.pure, Fin.sum_univ_succ]
    · intro t
      fin_cases t <;> norm_num [panel, only, FinDist.expect, FinDist.pure, Fin.sum_univ_succ]
    · intro t h
      fin_cases t <;> norm_num [panel, only, FinDist.expect, FinDist.pure,
        Fin.sum_univ_succ] at *
  rw [contrast_eq_affine_prediction (affineWeights q hq) only first only (panel 2) ht
    (1 / 2) (fun c (_ : Unit) ↦ ![(1 : ℝ), -1] c) (fun _ ↦ q)
    (by intro c; simp only [Fintype.sum_unique]; rfl)]
  norm_num [timeRegressionEffect, timeResidual, panel, only, FinDist.expect,
    FinDist.pure, Fin.sum_univ_succ]
  ring

/- The changing-target witness below follows Tetsuya Kaji’s review of PR #1371. -/

/-- The donors stay fixed. The treated pre path is `(q, -q)` and its post mean is `p`. -/
private def target (q p : ℝ) : Panel (Fin 2) Unit (Fin 2) Unit
  | .inl c, .inl t => if c = t then 1 else -1
  | .inl c, .inr _ => if c = 0 then 2 else -2
  | .inr _, .inl t => if t = 0 then q else -q
  | .inr _, .inr _ => p

/-- How the donor weights respond to `q`. -/
@[local simp] private def slope (c : Fin 2) : ℝ := if c = 0 then 1 / 4 else -1 / 4

/-- The all-donor ridge rule at penalty 4. -/
private def weights (q : ℝ) (hq : q ∈ Set.Icc (-2 : ℝ) 2) : FinDist (Fin 2) := by
  refine ⟨(fun c ↦ 1 / 2 + slope c * q), ?_, ?_⟩
  · intro c
    have h := affine_score_nonneg (1 / 2) (fun c (_ : Unit) ↦ slope c)
      (fun _ ↦ q) (fun _ ↦ -1 / 4) (fun _ ↦ 1 / 4)
      (by intro c j; fin_cases c <;> norm_num)
      (by intro c j; fin_cases c <;> norm_num)
      (by simp only [Fintype.sum_unique]
          rw [min_def]
          split_ifs <;> linarith [hq.1, hq.2]) c
    simpa using h
  · norm_num [Fin.sum_univ_two]
    ring

@[local simp] private theorem weights_apply (q : ℝ) (hq : q ∈ Set.Icc (-2 : ℝ) 2)
    (c : Fin 2) : weights q hq c = 1 / 2 + slope c * q := rfl

/-- One donor calculation serves every treated target whose scores stay nonnegative. -/
example (q p : ℝ) (hq : q ∈ Set.Icc (-2 : ℝ) 2) :
    unitFit only (target q p) 4 (weights q hq) 0 ∧ timeFit only (target q p) 0 first 0 ∧
      contrast (weights q hq) only first only (target q p) = p - 3 / 2 * q := by
  have ht : timeFit only (target q p) 0 first 0 := by
    apply isFit_of_support_kkt _ _ (by norm_num) _ _ (-2)
    · norm_num [target, only, FinDist.expect, FinDist.pure, Fin.sum_univ_succ]
    · intro t
      fin_cases t <;> norm_num [target, only, FinDist.expect, FinDist.pure, Fin.sum_univ_succ]
    · intro t h
      fin_cases t <;> norm_num [target, only, FinDist.expect, FinDist.pure,
        Fin.sum_univ_succ] at *
  refine ⟨?_, ht, ?_⟩
  · apply isFit_of_support_kkt _ _ (by norm_num) _ _ 2
    · norm_num [target, only, FinDist.expect, FinDist.pure, Fin.sum_univ_succ]
      ring
    · intro i
      apply le_of_eq
      fin_cases i <;> norm_num [target, only, FinDist.expect, FinDist.pure,
        Fin.sum_univ_succ] <;> ring
    · intro i _
      fin_cases i <;> norm_num [target, only, FinDist.expect, FinDist.pure,
        Fin.sum_univ_succ] <;> ring
  · rw [contrast_eq_affine_prediction (weights q hq) only first only (target q p) ht
      (1 / 2) (fun c (_ : Unit) ↦ slope c) (fun _ ↦ q)
      (by intro c; simp only [Fintype.sum_unique]; rfl)]
    norm_num [timeRegressionEffect, timeResidual, target, only, FinDist.expect,
      FinDist.pure, Fin.sum_univ_succ]
    ring

end
end MathEconLibTest.Econometrics.SyntheticDiDClosedForm
