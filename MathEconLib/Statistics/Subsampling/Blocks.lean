/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Statistics.Subsampling.Oracle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Balanced averages of disjoint block rows

Each row may partition observations into disjoint blocks. Rows may overlap
arbitrarily. The variance bound is preserved under averaging rows, with no
independence or equality of means across rows required. The combinatorial identity
representing a full subsampling CDF as this balanced average is a separate premise.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace MathEconLib.Statistics.Subsampling.Blocks

/-- A common variance upper bound is also a covariance upper bound. -/
theorem covariance_le_of_variance_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X Y : Ω → ℝ} {v : ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hvX : variance X μ ≤ v) (hvY : variance Y μ ≤ v) :
    covariance X Y μ ≤ v := by
  have h := variance_nonneg (fun ω => X ω - Y ω) μ
  rw [variance_fun_sub hX hY] at h
  linarith

/-- Arbitrary dependence across rows cannot increase the common variance bound
when rows receive equal weights. Equality of row means is unnecessary. -/
theorem variance_average_le {Ω ρ : Type*} [MeasurableSpace Ω]
    [Fintype ρ] [Nonempty ρ] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ρ → Ω → ℝ) (v : ℝ) (hX : ∀ r, MemLp (X r) 2 μ)
    (hv : ∀ r, variance (X r) μ ≤ v) :
    variance (fun ω => (∑ r, X r ω) / Fintype.card ρ) μ ≤ v := by
  classical
  simp only [div_eq_mul_inv, variance_mul_const, variance_fun_sum hX]
  have hcov : (∑ r, ∑ s, covariance (X r) (X s) μ) ≤
      (Fintype.card ρ : ℝ) ^ 2 * v := by
    calc
      _ ≤ ∑ _r : ρ, ∑ _s : ρ, v := by
        apply Finset.sum_le_sum
        intro r _
        apply Finset.sum_le_sum
        intro s _
        exact covariance_le_of_variance_le μ (hX r) (hX s) (hv r) (hv s)
      _ = _ := by simp [pow_two, mul_assoc]
  have hcard : (Fintype.card ρ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h := mul_le_mul_of_nonneg_right hcov (sq_nonneg ((Fintype.card ρ : ℝ)⁻¹))
  have hcancel : (Fintype.card ρ : ℝ) ^ 2 * v *
      ((Fintype.card ρ : ℝ)⁻¹) ^ 2 = v := by field_simp
  rwa [hcancel] at h

/-- The diagonal is exactly a fraction `1/K` of the ordered pairs of K blocks. -/
theorem overlapFraction_eq {κ : Type*} [Fintype κ] [Nonempty κ] :
    Oracle.overlapFraction (fun i j : κ => i = j) = 1 / (Fintype.card κ : ℝ) := by
  classical
  have hcard : (Fintype.card κ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [Oracle.overlapFraction]
  field_simp

/-- The grand average of K uncorrelated blocks per row has variance at most
`1/K`, regardless of dependence between rows. The rows may be permutations. -/
theorem variance_balanced_blocks_le {Ω ρ κ : Type*} [MeasurableSpace Ω]
    [Fintype ρ] [Nonempty ρ] [Fintype κ] [Nonempty κ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : ρ → κ → Ω → ℝ)
    (hY : ∀ r i, MemLp (Y r i) 2 μ)
    (hzero : ∀ r i j, i ≠ j → covariance (Y r i) (Y r j) μ = 0)
    (hvar : ∀ r i, variance (Y r i) μ ≤ 1) :
    variance (fun ω => (∑ r, (∑ i, Y r i ω) / Fintype.card κ) / Fintype.card ρ) μ
      ≤ 1 / (Fintype.card κ : ℝ) := by
  classical
  apply variance_average_le μ _ _
  · intro r
    simpa only [div_eq_mul_inv] using
      (memLp_finsetSum Finset.univ (fun i _ => hY r i)).mul_const
        ((Fintype.card κ : ℝ)⁻¹)
  · intro r
    rw [← overlapFraction_eq (κ := κ)]
    apply Oracle.variance_average_le_overlap μ (Y r) (fun i j => i = j) (hY r) (hzero r)
    intro i j hij
    subst j
    rw [covariance_self (hY r i).aemeasurable]
    exact hvar r i

/-- Transfer the block argument through an explicitly supplied balanced-average identity. -/
theorem variance_le_of_balanced_identity {Ω ρ κ : Type*} [MeasurableSpace Ω]
    [Fintype ρ] [Nonempty ρ] [Fintype κ] [Nonempty κ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : ρ → κ → Ω → ℝ) (G : Ω → ℝ)
    (hidentity : G = fun ω =>
      (∑ r, (∑ i, Y r i ω) / Fintype.card κ) / Fintype.card ρ)
    (hY : ∀ r i, MemLp (Y r i) 2 μ)
    (hzero : ∀ r i j, i ≠ j → covariance (Y r i) (Y r j) μ = 0)
    (hvar : ∀ r i, variance (Y r i) μ ≤ 1) :
    variance G μ ≤ 1 / (Fintype.card κ : ℝ) := by
  rw [hidentity]
  exact variance_balanced_blocks_le μ Y hY hzero hvar

end MathEconLib.Statistics.Subsampling.Blocks
