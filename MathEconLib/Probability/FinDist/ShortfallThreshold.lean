/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.ForMathlib.Order.WeightedShortfall
public import MathEconLib.Probability.FinDist.Expect

/-!
# Inverting a finite expected excess

A positive allowance pins down a unique cutoff. At zero allowance we select
the smallest feasible cutoff, the highest outcome with positive mass.
-/

@[expose] public section

namespace MathEconLib.Probability.FinDist

open WeightedShortfall

variable {ι : Type*} [Fintype ι] (d : FinDist ι) (x : ι → ℝ) (B k : ℝ)

/-- Least cutoff keeping expected excess at most the nonnegative allowance `B`. -/
noncomputable def shortfallThreshold : ℝ :=
  bound d.pmf x B (active d.pmf x B)

private theorem expect_excess (k : ℝ) :
    d.expect (fun i ↦ max (x i - k) 0) = loss d.pmf x k := by
  simp only [expect_eq_sum, smul_eq_mul, loss]

/-- The least feasible cutoff exhausts the allowance. -/
theorem expect_excess_threshold (hB : 0 ≤ B) :
    d.expect (fun i ↦ max (x i - d.shortfallThreshold x B) 0) = B := by
  rw [expect_excess]
  exact (active_spec d.pmf x B d.nonneg hB (by rw [d.sum_one]; exact one_pos)).2.1

/-- All feasible cutoffs form a closed upper ray. -/
theorem expect_excess_le_iff (hB : 0 ≤ B) :
    d.expect (fun i ↦ max (x i - k) 0) ≤ B ↔ d.shortfallThreshold x B ≤ k := by
  rw [expect_excess]
  exact (active_spec d.pmf x B d.nonneg hB (by rw [d.sum_one]; exact one_pos)).2.2.1 k

/-- At positive allowances there is exactly one cutoff giving equality. -/
theorem expect_excess_eq_iff (hB : 0 < B) :
    d.expect (fun i ↦ max (x i - k) 0) = B ↔ d.shortfallThreshold x B = k := by
  have h := d.expect_excess_threshold x B hB.le
  refine ⟨fun hk ↦ ?_, fun hk ↦ hk ▸ h⟩
  have hle := (d.expect_excess_le_iff x B k hB.le).mp hk.le
  rw [expect_excess] at h hk
  exact hle.eq_or_lt.resolve_right fun hlt ↦
    (loss_lt_of_pos d.pmf x d.nonneg hlt (h.symm ▸ hB)).ne (hk.trans h.symm)

/-- A zero budget rules out excess only on the support of the law. -/
theorem shortfallThreshold_zero_le_iff :
    d.shortfallThreshold x 0 ≤ k ↔ ∀ i, 0 < d.pmf i → x i ≤ k := by
  rw [← d.expect_excess_le_iff x 0 k le_rfl, expect_excess]
  have he : loss d.pmf x k ≤ 0 ↔ 0 = loss d.pmf x k :=
    ⟨fun h ↦ le_antisymm (loss_nonneg d.pmf x k d.nonneg) h, fun h ↦ h.ge⟩
  rw [he]
  simpa using sum_eq_loss_iff d.pmf x k d.nonneg ∅

end MathEconLib.Probability.FinDist
