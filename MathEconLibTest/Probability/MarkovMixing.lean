/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-!
# Block mixing through the public import

A two-period record of binary shocks shifts in a zero each period. Different most recent
shocks remain distinguishable for one period and disappear after two.
-/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.Probability.FinDist MathEconLib.Probability.FinDist.Markov

namespace MathEconLibTest.MarkovMixing

section Signatures

variable {S : Type*} [Fintype S] [DecidableEq S]

noncomputable example (P : S → FinDist S) : ℕ → S → FinDist S := blockRows P

example (P : S → FinDist S) (k : ℕ) (μ : FinDist S) :
    iterStep P k μ = finMixture μ (blockRows P k) :=
  iterStep_eq_finMixture_blockRows P k μ

variable [Nonempty S]

example (P : S → FinDist S) (μ π : FinDist S)
    (hπ : finMixture π P = π) {k b n : ℕ} (hn : k * b ≤ n) :
    (∑ s, |(iterStep P n μ).pmf s - π.pmf s|) / 2 ≤ dobrushin (blockRows P k) ^ b :=
  tv_iterStep_le_pow_of_mul_le P μ π hπ hn

example (P : S → FinDist S) (μ π : FinDist S)
    (hπ : finMixture π P = π) (k n : ℕ) :
    (∑ s, |(iterStep P n μ).pmf s - π.pmf s|) / 2 ≤ dobrushin (blockRows P k) ^ (n / k) :=
  tv_iterStep_le_pow_div P μ π hπ k n

example (P : S → FinDist S) (π : FinDist S)
    (hπ : finMixture π P = π) {k b : ℕ} {ε : ℝ} (h : dobrushin (blockRows P k) ^ b ≤ ε)
    (μ : FinDist S) {n : ℕ} (hn : k * b ≤ n) :
    (∑ s, |(iterStep P n μ).pmf s - π.pmf s|) / 2 ≤ ε :=
  tv_iterStep_le_of_block_power P π hπ h μ hn

end Signatures

private noncomputable def shift (s : Bool × Bool) : FinDist (Bool × Bool) :=
  pure (s.2, false)

private lemma stationary :
    finMixture (pure (false, false)) shift = pure (false, false) :=
  finMixture_pure_left _ shift

private lemma reset : dobrushin (blockRows shift 2) = 0 := by
  have rows (s : Bool × Bool) : blockRows shift 2 s = pure (false, false) := by
    change finMixture (finMixture (pure s) shift) shift = _
    rw [finMixture_pure_left]
    change finMixture (pure (s.2, false)) shift = _
    exact finMixture_pure_left _ shift
  have h := isLeast_finMixture_lipschitz_rowDiameter (blockRows shift 2)
  refine le_antisymm (h.2 ⟨le_rfl, ?_⟩) h.1.1
  apply (sum_abs_finMixture_sub_le_iff_row_pair_bound _ le_rfl).mpr
  intro i j
  rw [rows, rows]
  simp

/-- A complete block suffices, including at the first date after the block. -/
example (μ : FinDist (Bool × Bool)) :
    (∑ s, |(iterStep shift 3 μ).pmf s - (pure (false, false)).pmf s|) / 2 ≤ 0 := by
  refine tv_iterStep_le_of_block_power shift _ stationary (k := 2) (b := 1) ?_ μ (by decide)
  simp [reset]

/-- Five periods contain exactly two complete two-period blocks. -/
example (P : Bool → FinDist Bool) (μ π : FinDist Bool) (hπ : finMixture π P = π) :
    (∑ s, |(iterStep P 5 μ).pmf s - π.pmf s|) / 2 ≤ dobrushin (blockRows P 2) ^ 2 :=
  tv_iterStep_le_pow_div P μ π hπ 2 5

end MathEconLibTest.MarkovMixing
