/-
Copyright (c) 2026 Yannik Ole Schiffner, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner, Bo Cowgill
-/
module

public import MathEconLib.GameTheory.Stochastic.Payoffs
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Basic

import Mathlib.Tactic.Linarith

/-!
# Comparing average and discounted payoffs

An upper bound on the difference of two bounded sequences' averages for all horizons at least
`N` gives a bound on their normalized discounted payoff difference. The error from the short
prefix depends only on `N`, a common absolute bound, and the weight of the first stage.

## References

* Yannik Ole Schiffner (2026), [`Abel.lean`](https://github.com/yannikoleschiffner-afk/uniform-equilibrium-lean/blob/d6477649313542ebe722899ced3696ddeeeffc1b/lean/UniformEquilibrium/Abel.lean).
  The comparison below exposes the quantitative prefix error in `UE.abel`.
-/

@[expose] public noncomputable section

open Finset

namespace MathEconLib.GameTheory.Stochastic

private theorem hasSum_discounted_const (c : ℝ) {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1) :
    HasSum (fun t : ℕ ↦ l * (1 - l)^t * c) c := by
  have geo := hasSum_geometric_of_lt_one (sub_nonneg.mpr hl') (sub_lt_self 1 hl)
  simpa only [sub_sub_cancel, mul_inv_cancel₀ hl.ne', one_mul] using
    (geo.mul_left l).mul_right c

/-- The normalized discount weights preserve a constant sequence (Schiffner 2026). -/
theorem discounted_const (c : ℝ) {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1) :
    discounted (fun _ ↦ c) l = c :=
  (hasSum_discounted_const c hl hl').tsum_eq

/-- The normalized discounted series of an absolutely bounded sequence converges to
`discounted x l` (Schiffner 2026). -/
theorem hasSum_discounted_of_abs_le {x : ℕ → ℝ} {B l : ℝ}
    (hx : ∀ t, |x t| ≤ B) (hl : 0 < l) (hl' : l ≤ 1) :
    HasSum (fun t : ℕ ↦ l * (1 - l)^t * x t) (discounted x l) := by
  apply Summable.hasSum
  apply Summable.of_abs
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) ?_
    (hasSum_discounted_const B hl hl').summable
  intro t
  have weight_nonneg := mul_nonneg hl.le (pow_nonneg (sub_nonneg.mpr hl') t)
  rw [abs_mul, abs_of_nonneg weight_nonneg]
  exact mul_le_mul_of_nonneg_left (hx t) weight_nonneg

private theorem weighted_prefix_le {f : ℕ → ℝ} {C l : ℝ}
    (h : ∀ n, ∑ t ∈ range n, f t ≤ C) (hl : 0 < l) (hl' : l ≤ 1) (n : ℕ) :
    ∑ t ∈ range n, l * (1 - l)^t * f t ≤ l * C := by
  have weight_nonneg (k : ℕ) : 0 ≤ l * (1 - l)^k :=
    mul_nonneg hl.le (pow_nonneg (sub_nonneg.mpr hl') k)
  have withRemainder (k : ℕ) :
      (∑ t ∈ range k, l * (1 - l)^t * f t) +
        l * (1 - l)^k * (C - ∑ t ∈ range k, f t) ≤ l * C := by
    induction k with
    | zero => simp
    | succ k ih =>
      have step := mul_nonneg (mul_nonneg (weight_nonneg k) hl.le)
        (sub_nonneg.mpr (h (k + 1)))
      rw [sum_range_succ] at step
      rw [sum_range_succ, sum_range_succ, pow_succ]
      linarith only [ih, step]
  exact (le_add_of_nonneg_right
    (mul_nonneg (weight_nonneg n) (sub_nonneg.mpr (h n)))).trans (withRemainder n)

/-- Quantitative Abel comparison (Schiffner 2026). If long averages of `u` are at most the
corresponding averages of `v` plus `ε`, then their normalized discounted payoffs obey the same
comparison with an extra `2 * B * N * l` for the short prefix. -/
theorem discounted_le_add_of_average_le_add {u v : ℕ → ℝ} {B ε l : ℝ} {N : ℕ}
    (hu : ∀ t, |u t| ≤ B) (hv : ∀ t, |v t| ≤ B) (hε : 0 ≤ ε)
    (havg : ∀ n ≥ N, average u n ≤ average v n + ε) (hl : 0 < l) (hl' : l ≤ 1) :
    discounted u l ≤ discounted v l + (ε + 2 * B * N * l) := by
  have hB : 0 ≤ B := (abs_nonneg (u 0)).trans (hu 0)
  let C : ℝ := (N : ℝ) * (2 * B)
  have hC : 0 ≤ C := mul_nonneg (Nat.cast_nonneg N) (mul_nonneg (by norm_num) hB)
  have prefix_bound (n : ℕ) : ∑ t ∈ range n, (u t - v t - ε) ≤ C := by
    by_cases hn : N ≤ n
    · by_cases hz : n = 0
      · simpa only [hz, range_zero, sum_empty] using hC
      have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
      have ha := havg n hn
      unfold average at ha
      rw [div_add' _ _ _ hn'.ne', div_le_div_iff_of_pos_right hn'] at ha
      rw [sum_sub_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
      linarith only [ha, hC]
    · calc
        _ ≤ ∑ _t ∈ range n, (2 * B) :=
          sum_le_sum fun t _ ↦ by
            linarith only [(abs_le.mp (hu t)).2, (abs_le.mp (hv t)).1, hε]
        _ = (n : ℝ) * (2 * B) := by rw [sum_const, card_range, nsmul_eq_mul]
        _ ≤ C := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_of_not_ge hn))
          (mul_nonneg (by norm_num) hB)
  have summed := ((hasSum_discounted_of_abs_le hu hl hl').sub
    (hasSum_discounted_of_abs_le hv hl hl')).sub (hasSum_discounted_const ε hl hl')
  have bound : discounted u l - discounted v l - ε ≤ l * C := by
    refine le_of_tendsto' summed.tendsto_sum_nat fun n ↦ ?_
    simpa only [mul_sub] using weighted_prefix_le prefix_bound hl hl' n
  dsimp [C] at bound
  linarith only [bound]

end MathEconLib.GameTheory.Stochastic
