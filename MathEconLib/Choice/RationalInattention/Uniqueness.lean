/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Choice.RationalInattention.Criterion
public import MathEconLib.Choice.RationalInattention.Information

/-!
# Fibers of optimal default weights

Strictness of the log tangent identifies partition values on the prior support.
The default weights themselves are unique when this partition map is injective.
-/

@[expose] public section

noncomputable section
open MathEconLib.Probability
namespace MathEconLib.Choice.RI
variable {Ω J : Type*} [Fintype Ω] [Fintype J]

private theorem expect_partition_ratio (μ : FinDist Ω) (u : Ω → J → ℝ)
    (m n : FinDist J) :
    μ.expect (fun ω ↦ partition n (u ω) / partition m (u ω)) =
      n.expect (score μ u m) := by
  simp only [FinDist.expect, score, partition, smul_eq_mul, Finset.sum_div,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro ω _
  ring

/-- Certified weights form exactly one fiber of the partition map on prior support. -/
theorem certified_iff_partition_eq (μ : FinDist Ω) (u : Ω → J → ℝ)
    (m n : FinDist J) (hm : Certified μ u m) :
    Certified μ u n ↔ ∀ ω, 0 < μ.pmf ω → partition n (u ω) = partition m (u ω) := by
  constructor
  · intro hn
    have he : criterion μ u n = criterion μ u m :=
      le_antisymm (criterion_max_of_certified μ u m hm n)
        (criterion_max_of_certified μ u n hn m)
    let r : Ω → ℝ := fun ω ↦ partition n (u ω) / partition m (u ω)
    have hr (ω : Ω) : 0 < r ω := div_pos (partition_pos n _) (partition_pos m _)
    have hl : μ.expect (fun ω ↦ Real.log (r ω)) = 0 := by
      simp only [r, Real.log_div (partition_pos n _).ne' (partition_pos m _).ne',
        FinDist.expect_sub]
      exact sub_eq_zero.mpr he
    have hb : μ.expect r ≤ 1 := by
      rw [show μ.expect r = n.expect (score μ u m) from expect_partition_ratio μ u m n]
      simpa only [FinDist.expect_const] using n.expect_mono _ (fun _ ↦ (1 : ℝ)) hm
    have hs (ω : Ω) : 0 ≤ r ω - 1 - Real.log (r ω) :=
      sub_nonneg.mpr (Real.log_le_sub_one_of_pos (hr ω))
    have hz : μ.expect (fun ω ↦ r ω - 1 - Real.log (r ω)) = 0 := by
      apply le_antisymm
      · rw [FinDist.expect_sub, FinDist.expect_sub, FinDist.expect_const, hl]
        linarith
      · exact μ.expect_nonneg _ hs
    have hpoint := (expect_zero_mass μ _ (fun ω _ ↦ hs ω)).mp hz
    intro ω hω
    have heq : r ω = 1 := by
      by_contra hne
      have := Real.log_lt_sub_one_of_pos (hr ω) hne
      have := hpoint ω hω
      linarith
    exact (div_eq_one_iff_eq (partition_pos m _).ne').mp heq
  · intro heq
    have he : criterion μ u n = criterion μ u m :=
      expect_congr_mass μ (fun ω hω ↦ congrArg Real.log (heq ω hω))
    apply (criterion_max_iff μ u n).mp
    intro k
    rw [he]
    exact criterion_max_of_certified μ u m hm k

/-- Injectivity of the supported partition vector is sufficient for unique certified weights. -/
theorem certified_unique_of_partition_injective (μ : FinDist Ω) (u : Ω → J → ℝ)
    (hinj : Function.Injective (fun m : FinDist J ↦
      fun ω : {ω : Ω // 0 < μ.pmf ω} ↦ partition m (u ω)))
    (m n : FinDist J) (hm : Certified μ u m) (hn : Certified μ u n) : n = m := by
  apply hinj
  funext ω
  exact (certified_iff_partition_eq μ u m n hm).mp hn ω.val ω.property

/-- Equal entry scores are necessarily all one and certify the current weights. -/
theorem certified_of_equal_scores (μ : FinDist Ω) (u : Ω → J → ℝ) (m : FinDist J)
    (h : ∀ j k, score μ u m j = score μ u m k) : Certified μ u m := by
  have he : m.expect (score μ u m) = 1 := by
    rw [← expect_partition_ratio μ u m m]
    simp only [div_self (partition_pos m _).ne', FinDist.expect_const]
  intro j
  have hc : m.expect (score μ u m) = score μ u m j := by
    calc
      m.expect (score μ u m) = m.expect (fun _ ↦ score μ u m j) := by
        apply congrArg m.expect
        funext k
        exact h k j
      _ = score μ u m j := m.expect_const _
  linarith

/-- If all actions have the same payoff in each supported state, every weight is certified. -/
theorem certified_of_equal_payoffs (μ : FinDist Ω) (u : Ω → J → ℝ)
    (h : ∀ ω, 0 < μ.pmf ω → ∀ j k, u ω j = u ω k) (m : FinDist J) :
    Certified μ u m := by
  intro j
  have hp (ω : Ω) (hω : 0 < μ.pmf ω) : partition m (u ω) = Real.exp (u ω j) := by
    unfold partition
    simp_rw [h ω hω _ j]
    rw [← Finset.sum_mul, m.sum_one, one_mul]
  have he : score μ u m j = 1 := by
    unfold score
    calc
      μ.expect (fun ω ↦ Real.exp (u ω j) / partition m (u ω)) =
          μ.expect (fun _ ↦ (1 : ℝ)) := by
        apply expect_congr_mass
        intro ω hω
        rw [hp ω hω, div_self (Real.exp_pos _).ne']
      _ = 1 := μ.expect_const 1
  exact he.le

end MathEconLib.Choice.RI
