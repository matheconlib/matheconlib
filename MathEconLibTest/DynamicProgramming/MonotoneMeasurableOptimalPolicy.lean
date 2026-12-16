/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.MonotoneMeasurableOptimalPolicy

/-!
# Controls for the monotone measurable optimal policy composition

Positive: `f θ x = -(x - θ)^2` on `[0, 1]` — supermodular in `x` (a lattice
in one dimension: meet/join are min/max), increasing differences, unique
maximizer — admits a monotone measurable optimal policy.
Boundary/falsifier: without increasing differences monotonicity can fail
(`f θ x = -(x + θ)^2` maximizer decreases); the control records the
decreasing maximizer directly, so the Topkis hypothesis is load-bearing.
-/

@[expose] public section

open Filter Topology
open MathEconLib

namespace MathEconLibTest.MonotoneMeasurableOptimalPolicy

/-- Constant correspondences are upper hemicontinuous. -/
private theorem upperHemicontinuous_const {Θ X : Type*} [TopologicalSpace Θ]
    [TopologicalSpace X] (s : Set X) :
    UpperHemicontinuous (fun _ : Θ => s) := by
  intro θ U hU
  exact Filter.Eventually.of_forall fun _ => hU

/-- Constant correspondences are lower hemicontinuous. -/
private theorem lowerHemicontinuous_const {Θ X : Type*} [TopologicalSpace Θ]
    [TopologicalSpace X] (s : Set X) :
    LowerHemicontinuous (fun _ : Θ => s) := by
  rw [lowerHemicontinuous_iff]
  intro θ
  rw [lowerHemicontinuousAt_iff]
  intro U _ hmeet
  exact Filter.Eventually.of_forall fun _ => hmeet

/-- Supermodularity on `ℝ`: meet/join are min/max, and `{x ⊓ y, x ⊔ y} = {x, y}`. -/
private theorem supermodular_real (u : ℝ → ℝ) :
    ComparativeStatics.Supermodular u := by
  intro x y
  rcases le_total x y with h | h
  · rw [inf_eq_left.mpr h, sup_eq_right.mpr h]
  · rw [inf_eq_right.mpr h, sup_eq_left.mpr h, add_comm]

/-- Positive control: monotone measurable optimal policy for
`f θ x = -(x - θ)^2` over `[0, 1]`, `θ ∈ ℝ`. -/
theorem monotone_measurable_optimal_policy_example :
    ∃ σ : ℝ → ℝ, Measurable σ ∧ Monotone σ ∧
    (∀ θ, σ θ ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ θ y, y ∈ Set.Icc (0 : ℝ) 1 → -(y - θ) ^ 2 ≤ -(σ θ - θ) ^ 2 := by
  obtain ⟨σ, hσmeas, hσmono, hσargmax, -⟩ :=
    DynamicProgramming.exists_monotone_measurable_optimal_policy
      (C := fun _ : ℝ => Set.Icc (0 : ℝ) 1)
      (f := fun θ x => -(x - θ) ^ 2)
      (fun _ => isCompact_Icc)
      (fun _ => ⟨0, by norm_num⟩)
      (by continuity)
      (upperHemicontinuous_const _)
      (lowerHemicontinuous_const _)
      (fun θ => supermodular_real _)
      (by
        intro x y θ θ' hxy hθ
        simp only
        nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hθ)])
      (by
        intro θ θ' _
        intro a ha b hb
        exact ⟨⟨le_min ha.1 hb.1, (min_le_left a b).trans ha.2⟩,
          ⟨ha.1.trans (le_max_left a b), max_le ha.2 hb.2⟩⟩)
      (by
        intro θ x hx y hy
        -- Strict concavity: two maximizers of `-(· - θ)^2` coincide, since
        -- the midpoint would strictly beat both.
        by_contra hne
        have h1 := hx.2 y hy.1
        have h2 := hy.2 x hx.1
        have hm : (x + y) / 2 ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by linarith [hx.1.1, hy.1.1], by linarith [hx.1.2, hy.1.2]⟩
        have hmid := hx.2 _ hm
        simp only at h1 h2 hmid
        nlinarith [sq_pos_of_ne_zero (sub_ne_zero_of_ne hne)])
  exact ⟨σ, hσmeas, hσmono, fun θ => (hσargmax θ).1,
    fun θ y hy => (hσargmax θ).2 y hy⟩

/-- Falsifier control: `f θ x = -(x + θ)^2` over `[0, 1]` has decreasing
maximizers (`1` at `θ = -1`, `0` at `θ = 1`); increasing differences fails
and no monotone optimal policy exists. The Topkis hypothesis is essential. -/
example : ¬ ∃ σ : ℝ → ℝ, Monotone σ ∧
    ∀ θ, σ θ ∈ Berge.argmaxSet (fun _ : ℝ => Set.Icc (0 : ℝ) 1)
      (fun θ x => -(x + θ) ^ 2) θ := by
  rintro ⟨σ, hσmono, hσargmax⟩
  have h1 : σ (-1) = 1 := by
    have h := (hσargmax (-1)).2 1 (by norm_num)
    have hmem := (hσargmax (-1)).1
    simp only at h
    nlinarith [hmem.1, hmem.2, sq_nonneg (σ (-1) - 1)]
  have h2 : σ 1 = 0 := by
    have h := (hσargmax 1).2 0 (by norm_num)
    have hmem := (hσargmax 1).1
    simp only at h
    nlinarith [hmem.1, hmem.2, sq_nonneg (σ 1)]
  have hle := hσmono (show (-1 : ℝ) ≤ 1 by norm_num)
  rw [h1, h2] at hle
  norm_num at hle

end MathEconLibTest.MonotoneMeasurableOptimalPolicy
