/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy Jose Guerra Barretto de Queiroz
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-!
# Approachability from a sequence of supporting half-spaces

Adapted from BlackwellApproachability.lean at Arthur742Ramos/blackwell-approachability-lean
revision 42b9d7c. See licenses/blackwell-approachability-lean.txt for the BSD notice.
-/

@[expose] public section

namespace MathEconLib.GameTheory.Approachability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Average of the first `t` vectors, with the empty average set to zero. -/
noncomputable def average (x : ℕ → E) (t : ℕ) : E :=
  (t : ℝ)⁻¹ • ∑ i ∈ Finset.range t, x i

lemma smul_average (x : ℕ → E) (t : ℕ) :
    (t : ℝ) • average x t = ∑ i ∈ Finset.range t, x i := by
  by_cases ht : t = 0
  · simp [ht]
  exact smul_inv_smul₀ (by exact_mod_cast ht) _

/-- The old projection is a competitor for the new average. Its supporting half-space
bounds the increase in squared cumulative distance by `K ^ 2` per step. -/
theorem infDist_average_le_div_sqrt {S : Set E} {x π : ℕ → E} {K : ℝ}
    (hmem : ∀ t, π t ∈ S) (hbound : ∀ t, ‖x t - π t‖ ≤ K)
    (hproj : ∀ t, 0 < t → ‖average x t - π t‖ = Metric.infDist (average x t) S)
    (hinner : ∀ t, 0 < t → inner ℝ (average x t - π t) (x t - π t) ≤ 0)
    {T : ℕ} (hT : 0 < T) :
    Metric.infDist (average x T) S ≤ K / Real.sqrt T := by
  have energy (t : ℕ) : ‖(t : ℝ) • (average x t - π t)‖ ^ 2 ≤ (t : ℝ) * K ^ 2 := by
    induction t with
    | zero => simp
    | succ t ih =>
      have best : ‖average x (t+1) - π (t+1)‖ ≤ ‖average x (t+1) - π t‖ := by
        rw [hproj _ (Nat.succ_pos _), ← dist_eq_norm]
        exact Metric.infDist_le_dist_of_mem (hmem t)
      have cross : inner ℝ ((t : ℝ) • (average x t - π t)) (x t - π t) ≤ 0 := by
        by_cases ht : t = 0
        · simp [ht]
        rw [real_inner_smul_left]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hinner t (Nat.pos_of_ne_zero ht))
      have step : ((t+1 : ℕ) : ℝ) • (average x (t+1) - π t) =
          (t : ℝ) • (average x t - π t) + (x t - π t) := by
        rw [smul_sub, smul_average, Finset.sum_range_succ, smul_sub, smul_average,
          Nat.cast_succ, add_smul, one_smul]
        abel
      refine (pow_le_pow_left₀ (norm_nonneg _)
        (show _ ≤ ‖((t+1 : ℕ) : ℝ) • (average x (t+1) - π t)‖ by
          rw [norm_smul, norm_smul]
          exact mul_le_mul_of_nonneg_left best (norm_nonneg _)) 2).trans ?_
      rw [step, norm_add_sq_real, Nat.cast_succ, add_mul, one_mul]
      linarith [pow_le_pow_left₀ (norm_nonneg _) (hbound t) 2]
  have ht : 0 < (T : ℝ) := by exact_mod_cast hT
  have hk := (norm_nonneg _).trans (hbound 0)
  have h := Real.le_sqrt_of_sq_le (energy T)
  rw [norm_smul, Real.norm_of_nonneg ht.le, hproj _ hT, Real.sqrt_mul ht.le,
    Real.sqrt_sq hk] at h
  apply (le_div_iff₀ (Real.sqrt_pos.mpr ht)).2
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr ht)
  rwa [← mul_assoc, mul_right_comm, ← sq, Real.sq_sqrt ht.le]

end MathEconLib.GameTheory.Approachability
