/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Choice.RationalInattention.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Maximizing expected log partition on the simplex

The log tangent bounds the global objective gap. Testing directions towards every vertex
gives the reverse implication, even when the candidate lies on a proper face.

## References

Andrew Caplin, Mark Dean and John Leahy (2019), *Rational Inattention, Optimal Consideration Sets,
and Stochastic Choice*, Review of Economic Studies 86(3), 1061–1094.
[DOI](https://doi.org/10.1093/restud/rdy037). We study the finite Shannon case.
-/

@[expose] public section

noncomputable section
open BigOperators MathEconLib.Probability
open scoped Topology
namespace MathEconLib.Choice.RI
variable {Ω J : Type*} [Fintype Ω] [Fintype J]

/-- The log tangent gives a global certificate, including boundary weights. -/
theorem criterion_gap_le (μ : FinDist Ω) (u : Ω → J → ℝ) (m n : FinDist J) :
    criterion μ u n - criterion μ u m ≤ n.expect (score μ u m) - 1 := by
  have hex : μ.expect (fun ω ↦ partition n (u ω) / partition m (u ω)) =
      n.expect (score μ u m) := by
    simp only [FinDist.expect, score, partition, smul_eq_mul, Finset.sum_div,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro ω _
    ring
  calc
    criterion μ u n - criterion μ u m =
        μ.expect (fun ω ↦ Real.log (partition n (u ω) / partition m (u ω))) := by
      simp only [Real.log_div (partition_pos n _).ne' (partition_pos m _).ne',
        FinDist.expect_sub, criterion]
    _ ≤ μ.expect (fun ω ↦ partition n (u ω) / partition m (u ω) - 1) :=
      μ.expect_mono _ _ fun ω ↦ Real.log_le_sub_one_of_pos
        (div_pos (partition_pos n _) (partition_pos m _))
    _ = n.expect (score μ u m) - 1 := by
      rw [FinDist.expect_sub, FinDist.expect_const, hex]

/-- A bound on every action score suffices for a global maximum. -/
theorem criterion_max_of_certified (μ : FinDist Ω) (u : Ω → J → ℝ) (m : FinDist J)
    (h : Certified μ u m) : ∀ n, criterion μ u n ≤ criterion μ u m := by
  intro n
  have hb : n.expect (score μ u m) ≤ 1 := by
    simpa only [FinDist.expect_const] using n.expect_mono _ (fun _ ↦ (1 : ℝ)) h
  have := criterion_gap_le μ u m n
  linarith

private theorem partition_mixture (m n : FinDist J) (v : J → ℝ) (t : unitInterval) :
    partition (FinDist.mixture t n m) v =
      (t : ℝ) * partition n v + (1 - (t : ℝ)) * partition m v := by
  simp only [partition, FinDist.mixture_pmf, add_mul, mul_assoc,
    Finset.sum_add_distrib, Finset.mul_sum]

/-- Test a maximizing distribution against every vertex, including unused actions. -/
theorem certified_of_criterion_max (μ : FinDist Ω) (u : Ω → J → ℝ) (m : FinDist J)
    (h : ∀ n, criterion μ u n ≤ criterion μ u m) : Certified μ u m := by
  classical
  intro j
  let F : ℝ → ℝ := fun t ↦ μ.expect fun ω ↦
    Real.log (t * Real.exp (u ω j) + (1 - t) * partition m (u ω))
  have hzero : F 0 = criterion μ u m := by simp [F, criterion]
  have hmax (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : F t ≤ F 0 := by
    have hh := h (FinDist.mixture ⟨t, ht⟩ (FinDist.pure j) m)
    simp only [criterion, partition_mixture] at hh
    simpa [partition, FinDist.pure_pmf, F] using hh
  have hd : HasDerivAt F (score μ u m j - 1) 0 := by
    have hh : HasDerivAt F
        (μ.expect fun ω ↦ (Real.exp (u ω j) - partition m (u ω)) /
          partition m (u ω)) 0 := by
      unfold F FinDist.expect
      simp only [smul_eq_mul]
      have hω (ω : Ω) : HasDerivAt
          (fun t : ℝ ↦ μ.pmf ω * Real.log
            (t * Real.exp (u ω j) + (1 - t) * partition m (u ω)))
          (μ.pmf ω * ((Real.exp (u ω j) - partition m (u ω)) /
            partition m (u ω))) 0 := by
        apply HasDerivAt.const_mul
        have hh := (((hasDerivAt_id (0 : ℝ)).mul_const (Real.exp (u ω j))).add
          (((hasDerivAt_const (0 : ℝ) 1).sub (hasDerivAt_id (0 : ℝ))).mul_const
            (partition m (u ω))))
        simpa [sub_eq_add_neg] using hh.log (by simpa using (partition_pos m (u ω)).ne')
      exact HasDerivAt.fun_sum (u := Finset.univ) (fun ω _ ↦ hω ω)
    convert hh using 1
    rw [show (fun ω ↦ (Real.exp (u ω j) - partition m (u ω)) / partition m (u ω)) =
        (fun ω ↦ Real.exp (u ω j) / partition m (u ω) - 1) by
      funext ω
      rw [sub_div, div_self (partition_pos m _).ne']]
    rw [FinDist.expect_sub, FinDist.expect_const]
    rfl
  have hn : score μ u m j - 1 ≤ 0 := by
    apply le_of_tendsto hd.tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin,
      (show ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), t < 1 from
        (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds)]
      with t ht ht1
    simp only [zero_add, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt ht))
      (sub_nonpos.mpr (hmax t ⟨le_of_lt ht, le_of_lt ht1⟩))
  linarith

/-- Global optimality is exactly the score certificate, without interiority. -/
theorem criterion_max_iff (μ : FinDist Ω) (u : Ω → J → ℝ) (m : FinDist J) :
    (∀ n, criterion μ u n ≤ criterion μ u m) ↔ Certified μ u m :=
  ⟨certified_of_criterion_max μ u m, criterion_max_of_certified μ u m⟩

end MathEconLib.Choice.RI
