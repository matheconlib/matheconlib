/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

public import MathEconLib.Competition.Cournot.Linear
public import MathEconLib.GameTheory.Strategic.Potential
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Cournot competition as an exact potential game

`MathEconLib.Competition.Cournot` models `n` firms that face inverse demand `a - b * Q` at total
quantity `Q` and have common marginal cost `k`. Its module documentation leaves open the shutdown
equilibrium of the game with nonnegative quantities when `a < k`. This file proves it with an exact
potential.

With `Q = ∑ j, q j`, the function

  `Φ q = (a - k) * Q - b / 2 * Q ^ 2 - b / 2 * ∑ j, q j ^ 2`

is an exact potential for `unconstrainedGame n a b k`, the game on real quantities: when a firm
changes its quantity, its profit changes by exactly the change in `Φ`. The identity holds for all
real quantities and parameters. `Φ` is the potential that Monderer and Shapley (1996, Section 1,
equation (1.2)) give for Cournot competition with linear inverse demand, with cost `k * q` for each
firm and with their `b * ∑_{i < j} q i * q j` written as `b / 2 * (Q ^ 2 - ∑ j, q j ^ 2)`. The game
`game n a b k` with nonnegative quantities translates the actions of `unconstrainedGame n a b k`,
so `IsExactPotential.comapActions` carries `Φ` to it.

* Shutdown: if `0 ≤ b` and `a ≤ k`, every term of `Φ` is nonpositive at nonnegative quantities and
  zero when no firm produces. So shutdown maximizes `Φ` over nonnegative profiles, and by
  `IsExactPotential.isNash_of_isMaxOn` it is a Nash equilibrium.
* Interior: if `0 < b` and `q*` is `symmetricQuantity n a b k`, then
  `Φ q* - Φ q = b / 2 * ((Q - n * q*) ^ 2 + ∑ j, (q j - q*) ^ 2)`. So the symmetric profile
  maximizes `Φ` over all real profiles, which re-derives `unconstrained_symmetricProfile_isNash`
  from the potential alone.

## Main statements

* `unconstrainedGame_isExactPotential` and `game_isExactPotential`: `Φ` is an exact potential for
  the game on real quantities and for the game on nonnegative quantities.
* `shutdown_isNash`: if `0 ≤ b` and `a ≤ k`, every firm producing nothing is a Nash equilibrium of
  the game with nonnegative quantities.
* `symmetricProfile_isMaxOn_potential`: if `0 < b`, the symmetric profile maximizes `Φ`.

## References

Dov Monderer and Lloyd S. Shapley (1996), *Potential Games*, *Games and Economic Behavior*
**14**(1), 124–143, Section 1. [DOI: 10.1006/game.1996.0044](https://doi.org/10.1006/game.1996.0044).
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.Competition.Cournot.Potential

open Finset
open MathEconLib.Competition.Cournot MathEconLib.GameTheory

/-- The Cournot potential `(a - k) * Q - b / 2 * Q ^ 2 - b / 2 * ∑ j, q j ^ 2` at total quantity
`Q = ∑ j, q j`. -/
def potential {n : ℕ} (a b k : ℝ) (q : Fin n → ℝ) : ℝ :=
  (a - k) * ∑ j, q j - b / 2 * (∑ j, q j) ^ 2 - b / 2 * ∑ j, q j ^ 2

/-- When firm `i` changes its quantity to `x`, a sum over firms changes by the change in `i`'s
term. -/
private theorem sum_update {n : ℕ} (g : ℝ → ℝ) (q : Fin n → ℝ) (i : Fin n) (x : ℝ) :
    ∑ j, g (Function.update q i x j) = ∑ j, g (q j) - g (q i) + g x := by
  have hu := add_sum_erase univ (fun j ↦ g (Function.update q i x j)) (mem_univ i)
  have hq := add_sum_erase univ (fun j ↦ g (q j)) (mem_univ i)
  have he : ∑ j ∈ univ.erase i, g (Function.update q i x j) = ∑ j ∈ univ.erase i, g (q j) :=
    sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  simp only [Function.update_self] at hu
  linarith

/-- `Φ` is an exact potential for the game on real quantities. -/
theorem unconstrainedGame_isExactPotential (n : ℕ) (a b k : ℝ) :
    (unconstrainedGame n a b k).IsExactPotential (potential a b k) := by
  intro q i x
  simp only [unconstrainedGame, profit, potential, Function.update_self,
    sum_update (fun y ↦ y) q i x, sum_update (fun y ↦ y ^ 2) q i x]
  ring

/-- `Φ` is an exact potential for the game on nonnegative quantities. -/
theorem game_isExactPotential (n : ℕ) (a b k : ℝ) :
    (game n a b k).IsExactPotential fun q ↦ potential a b k fun i ↦ (q i).val :=
  (unconstrainedGame_isExactPotential n a b k).comapActions
    fun _ (q : {q : ℝ // 0 ≤ q}) ↦ q.val

/-- If demand does not slope upward and marginal cost is at least the demand intercept, every firm
producing nothing is a Nash equilibrium of the game with nonnegative quantities: shutdown
maximizes the potential. -/
theorem shutdown_isNash (n : ℕ) (a b k : ℝ) (hb : 0 ≤ b) (hk : a ≤ k) :
    (game n a b k).IsNash fun _ ↦ ⟨0, le_rfl⟩ := by
  refine (game_isExactPotential n a b k).isNash_of_isMaxOn (isMaxOn_univ_iff.2 fun r ↦ ?_)
  have hQ : 0 ≤ ∑ j, (r j).val := sum_nonneg fun j _ ↦ (r j).2
  have hS : 0 ≤ ∑ j, (r j).val ^ 2 := sum_nonneg fun j _ ↦ sq_nonneg _
  simp only [potential, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero,
    mul_zero, sub_zero]
  nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hk) hQ,
    mul_nonneg hb (sq_nonneg (∑ j, (r j).val)), mul_nonneg hb hS]

/-- If demand slopes downward, the symmetric profile maximizes `Φ` over all real profiles. -/
theorem symmetricProfile_isMaxOn_potential (n : ℕ) (a b k : ℝ) (hb : 0 < b) :
    IsMaxOn (potential (n := n) a b k) Set.univ fun _ ↦ symmetricQuantity n a b k := by
  refine isMaxOn_univ_iff.2 fun q ↦ ?_
  set c := symmetricQuantity n a b k with hc
  have hb0 : b ≠ 0 := hb.ne'
  have hn0 : (n : ℝ) + 1 ≠ 0 := by positivity
  -- The first-order condition of the symmetric profile.
  have hfoc : a - k = b * ((n : ℝ) + 1) * c := by
    rw [hc, symmetricQuantity]
    field_simp
  have hdev : ∑ j, (q j - c) ^ 2 = ∑ j, q j ^ 2 - 2 * c * ∑ j, q j + n * c ^ 2 := by
    have h1 : ∑ j, (q j - c) ^ 2 = ∑ j, (q j ^ 2 - 2 * c * q j + c ^ 2) :=
      sum_congr rfl fun j _ ↦ by ring
    rw [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hnn : 0 ≤ ∑ j, (q j - c) ^ 2 := sum_nonneg fun j _ ↦ sq_nonneg _
  have hdev' : b * ∑ j, (q j - c) ^ 2 = b * (∑ j, q j ^ 2 - 2 * c * ∑ j, q j + n * c ^ 2) := by
    rw [hdev]
  simp only [potential, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hfoc]
  nlinarith [mul_nonneg hb.le hnn, mul_nonneg hb.le (sq_nonneg (∑ j, q j - n * c)), hdev']

/-- The potential re-derives `unconstrained_symmetricProfile_isNash`. -/
example (n : ℕ) (a b k : ℝ) (hb : 0 < b) :
    (unconstrainedGame n a b k).IsNash fun _ ↦ symmetricQuantity n a b k :=
  (unconstrainedGame_isExactPotential n a b k).isNash_of_isMaxOn
    (symmetricProfile_isMaxOn_potential n a b k hb)

/-! ### A duopoly with marginal cost above the demand intercept -/

/-- With inverse demand `1 - Q` and marginal cost `2`, the symmetric stationary quantity is
negative, so it is not a feasible quantity. -/
example : symmetricQuantity 2 1 1 2 = -1 / 3 := by norm_num [symmetricQuantity]

/-- Shutdown is a Nash equilibrium of this duopoly. -/
example : (game 2 1 1 2).IsNash fun _ ↦ ⟨0, le_rfl⟩ :=
  shutdown_isNash 2 1 1 2 zero_le_one one_le_two

end MathEconLibExamples.Competition.Cournot.Potential
