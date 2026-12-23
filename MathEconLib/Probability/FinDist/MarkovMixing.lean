/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Markov
public import MathEconLib.Probability.FinDist.MixtureStability

/-!
# Mixing from a finite Markov block

A supplied stationary law gives a benchmark. If the largest row TV distance after
`k` periods is `q < 1`, each complete block buys a factor of `q`. The estimate
also covers an incomplete final block and exact convergence when `q = 0`.
-/

@[expose] public section

namespace MathEconLib.Probability.FinDist.Markov

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Rows of the transition over a horizon of `k` periods. -/
noncomputable def blockRows (P : S → FinDist S) (k : ℕ) (s : S) : FinDist S :=
  iterStep P k (pure s)

/-- Iteration acts on an arbitrary initial law by mixing the point-mass trajectories. -/
theorem iterStep_eq_finMixture_blockRows (P : S → FinDist S) (k : ℕ) (μ : FinDist S) :
    iterStep P k μ = finMixture μ (blockRows P k) := by
  induction k with
  | zero => exact (finMixture_pure_right μ).symm
  | succ k ih =>
    rw [iterStep_succ, step_eq_finMixture, ih, finMixture_assoc]
    congr 1
    funext s
    exact (iterStep_succ P k (pure s)).symm

variable [Nonempty S]

/-- The TV error after at least `b` complete blocks is bounded uniformly over initial laws.
The base case absorbs the remaining periods using the unit diameter of probability laws. -/
theorem tv_iterStep_le_pow_of_mul_le (P : S → FinDist S) (μ π : FinDist S)
    (hπ : finMixture π P = π) {k b n : ℕ} (hn : k * b ≤ n) :
    (∑ s, |(iterStep P n μ).pmf s - π.pmf s|) / 2 ≤ dobrushin (blockRows P k) ^ b := by
  induction b generalizing n with
  | zero =>
    rw [pow_zero, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    let ν := iterStep P n μ
    calc
      _ ≤ ∑ s, (ν.pmf s + π.pmf s) := by
        apply Finset.sum_le_sum
        intro s _
        simpa only [sub_zero, zero_sub, abs_neg, abs_of_nonneg (ν.nonneg s),
          abs_of_nonneg (π.nonneg s)] using abs_sub_le (ν.pmf s) 0 (π.pmf s)
      _ = _ := by rw [Finset.sum_add_distrib, ν.sum_one, π.sum_one]; norm_num
  | succ b ih =>
    rw [Nat.mul_succ] at hn
    have prev := ih (n := n - k) (by omega)
    have h := (isLeast_finMixture_lipschitz_rowDiameter (blockRows P k)).1
    have bound := h.2 (iterStep P (n - k) μ) π
    rw [← iterStep_eq_finMixture_blockRows, ← iterStep_eq_finMixture_blockRows,
      (stationary_iff_iterStep P π).mp hπ k, ← iterStep_add,
      show k + (n - k) = n by omega] at bound
    rw [pow_succ']
    exact (div_le_div_of_nonneg_right bound (by norm_num : (0 : ℝ) ≤ 2)).trans
      (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left prev h.1)

/-- At any horizon the number of complete blocks is the integer quotient. -/
theorem tv_iterStep_le_pow_div (P : S → FinDist S) (μ π : FinDist S)
    (hπ : finMixture π P = π) (k n : ℕ) :
    (∑ s, |(iterStep P n μ).pmf s - π.pmf s|) / 2 ≤ dobrushin (blockRows P k) ^ (n / k) :=
  tv_iterStep_le_pow_of_mul_le P μ π hπ (Nat.mul_div_le n k)

/-- A block power below the tolerance certifies every later date, uniformly in the initial law. -/
theorem tv_iterStep_le_of_block_power (P : S → FinDist S) (π : FinDist S)
    (hπ : finMixture π P = π) {k b : ℕ} {ε : ℝ} (h : dobrushin (blockRows P k) ^ b ≤ ε)
    (μ : FinDist S) {n : ℕ} (hn : k * b ≤ n) :
    (∑ s, |(iterStep P n μ).pmf s - π.pmf s|) / 2 ≤ ε :=
  (tv_iterStep_le_pow_of_mul_le P μ π hπ hn).trans h

end MathEconLib.Probability.FinDist.Markov
