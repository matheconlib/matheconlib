/-
Copyright (c) 2026 Victor H. Aguiar, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar, Bo Cowgill
-/
module

public import MathEconLib.Probability.FinDist.Expect

/-!
# Fixed finite aggregation

An arbitrary finite index type can represent selected cohort-time cells. Fixed
nonnegative weights sum to one, as in the aggregate targets in Baker, Callaway,
Cunningham, Goodman-Bacon and Sant'Anna (2026), *Difference-in-Differences Designs:
A Practitioner's Guide*, [Section 5.2.4](https://psantanna.com/files/DiD_JEL.pdf#page=45).
Identification of each cell is supplied through its score expectation.

The expectation and bias identities require no independence among cell scores.
Sampling concentration and confidence intervals are developed in `DiDWeighted`.
-/

@[expose] public section

open BigOperators MathEconLib.Probability

namespace MathEconLib.Examples.Econometrics.StaggeredDiD.Weighted

variable {K Ξ : Type*} [Fintype K]

/-- The fixed convex aggregate of cell scores in one block. -/
noncomputable def score (w : FinDist K) (φ : K → Ξ → ℝ) (z : Ξ) : ℝ :=
  w.expect (fun k ↦ φ k z)

/-- Average the aggregate scores from `N` sampling blocks. -/
noncomputable def average (w : FinDist K) (φ : K → Ξ → ℝ) (N : ℕ)
    (z : Fin N → Ξ) : ℝ :=
  ∑ i, (1 / (N : ℝ)) * score w φ (z i)

/-- Common cell bounds also bound their fixed convex aggregate. -/
theorem score_mem_Icc (w : FinDist K) (φ : K → Ξ → ℝ) (z : Ξ) (L U : ℝ)
    (bounded : ∀ k, φ k z ∈ Set.Icc L U) : score w φ z ∈ Set.Icc L U := by
  unfold score
  constructor
  · simpa only [FinDist.expect_const] using
      w.expect_mono (fun _ ↦ L) _ (fun k ↦ (bounded k).1)
  · simpa only [FinDist.expect_const] using
      w.expect_mono _ (fun _ ↦ U) (fun k ↦ (bounded k).2)

variable [Fintype Ξ]

/-- Cell expectation identities pass to their fixed weighted target without any
independence assumption within the block. -/
theorem score_expect (w : FinDist K) (B : FinDist Ξ) (φ : K → Ξ → ℝ)
    (τ : K → ℝ) (h : ∀ k, B.expect (φ k) = τ k) :
    B.expect (score w φ) = w.expect τ := by
  have swap : B.expect (score w φ) = w.expect (fun k ↦ B.expect (φ k)) := by
    simp only [score, FinDist.expect_eq_sum, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro z _
    exact mul_left_comm _ _ _
  rw [swap]
  simp only [h]

/-- Average signed bounds on expected score minus target over the cells the study uses.
No condition on bias is needed at zero weight. -/
theorem score_bias_mem_Icc_of_support (w : FinDist K) (B : FinDist Ξ) (φ : K → Ξ → ℝ)
    (τ l u : K → ℝ) (h : ∀ k, 0 < w k → B.expect (φ k) - τ k ∈ Set.Icc (l k) (u k)) :
    B.expect (score w φ) - w.expect τ ∈ Set.Icc (w.expect l) (w.expect u) := by
  rw [score_expect w B φ (fun k ↦ B.expect (φ k)) (fun _ ↦ rfl), ← FinDist.expect_sub]
  exact ⟨w.expect_mono_of_support _ _ fun k hk ↦ (h k (Finset.mem_filter.mp hk).2).1,
    w.expect_mono_of_support _ _ fun k hk ↦ (h k (Finset.mem_filter.mp hk).2).2⟩

/-- Cell-specific bias bounds pass to the aggregate with the same fixed weights. -/
theorem score_bias_le (w : FinDist K) (B : FinDist Ξ) (φ : K → Ξ → ℝ)
    (τ δ : K → ℝ) (h : ∀ k, |B.expect (φ k) - τ k| ≤ δ k) :
    |B.expect (score w φ) - w.expect τ| ≤ w.expect δ := by
  have hb := score_bias_mem_Icc_of_support w B φ τ (fun k ↦ -δ k) δ
    (fun k _ ↦ abs_le.mp (h k))
  rw [abs_le]
  simpa only [Set.mem_Icc, FinDist.expect_eq_sum, smul_neg, Finset.sum_neg_distrib] using hb

end MathEconLib.Examples.Econometrics.StaggeredDiD.Weighted
