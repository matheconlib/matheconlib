/-
Copyright (c) 2026 Jingyuan Li, Bradford Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingyuan Li, Bradford Cowgill
-/
module

public import MathEconLib.ForMathlib.Analysis.Convex.Hinge
public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Tactic.Linarith

/-!
# The increasing concave order for finite payoff lotteries

A finite payoff lottery is a finite distribution `d : FinDist α` together with real payoffs
`x : α → ℝ`. The lottery `(d, x)` is below `(e, y)` in the increasing concave order when every
expected shortfall below a threshold is weakly smaller under `(e, y)`:
`E_e (t - y)⁺ ≤ E_d (t - x)⁺` for every real `t`. This is second-order stochastic dominance of
`(e, y)` over `(d, x)`. It has the direction of `StochasticLE μ ν`, with the larger lottery
second. The two lotteries may have different atom types.

The main result characterizes the order by expected utility: `(d, x)` is below `(e, y)` exactly
when every increasing, concave utility has a weakly larger expectation under `(e, y)`. No
integrability or boundedness hypotheses are needed. One direction uses the utilities
`z ↦ -(t - z)⁺`. The other writes an increasing, concave utility on the finitely many payoffs as an
affine function with nonnegative slope minus a nonnegative combination of hinges, by
`ConvexOn.exists_eq_affine_add_sum_hinge`. The hinges are ordered by hypothesis, and the means are
ordered by taking `t` above every payoff.

## Main definitions

* `FinDist.IncreasingConcaveLE`: The increasing concave order on finite payoff lotteries.

## Main statements

* `FinDist.increasingConcaveLE_iff_expect_le`: The order holds iff every increasing, concave
  utility has a weakly larger expectation under the second lottery.
* `FinDist.increasingConcaveLE_iff_expect_le_on`: The same characterization on a convex
  domain containing both payoff ranges.
* `FinDist.IncreasingConcaveLE.expect_le`: The order compares mean payoffs.

## Tags

stochastic dominance, second-order stochastic dominance, increasing concave order, risk aversion,
expected shortfall
-/

@[expose] public section

open Finset

namespace MathEconLib.Probability.FinDist

variable {α β : Type*} [Fintype α] [Fintype β]

/-- **Increasing concave order on finite payoff lotteries.** The lottery `d` with payoffs `x` is
below `e` with payoffs `y` when, at every threshold `t`, the expected shortfall `E (t - payoff)⁺`
is weakly smaller under `(e, y)`. Equivalently, every increasing, concave utility has a weakly
larger expectation under `(e, y)` (`increasingConcaveLE_iff_expect_le`). The atom types of the
two lotteries are independent. -/
def IncreasingConcaveLE (d : FinDist α) (x : α → ℝ) (e : FinDist β) (y : β → ℝ) : Prop :=
  ∀ t : ℝ, e.expect (fun b ↦ max (t - y b) 0) ≤ d.expect (fun a ↦ max (t - x a) 0)

/-- Above every payoff, the expected shortfall is the threshold minus the mean payoff. -/
private theorem expect_max_sub_eq (d : FinDist α) {x : α → ℝ} {t : ℝ} (ht : ∀ a, x a ≤ t) :
    d.expect (fun a ↦ max (t - x a) 0) = t - d.expect x := by
  simp only [expect_eq_sum, smul_eq_mul, max_eq_left (sub_nonneg.mpr (ht _)), mul_sub,
    sum_sub_distrib, ← sum_mul, d.sum_one, one_mul]

/-- The expectation of an affine function minus a combination of hinges is the same combination
of the mean payoff and the expected shortfalls. -/
private theorem expect_affine_sub_sum_hinge (d : FinDist α) (x : α → ℝ) (c a : ℝ) (P : Finset ℝ)
    (w : ℝ → ℝ) :
    d.expect (fun i ↦ c + a * x i - ∑ k ∈ P, w k * max (k - x i) 0) =
      c + a * d.expect x - ∑ k ∈ P, w k * d.expect (fun i ↦ max (k - x i) 0) := by
  simp only [expect_eq_sum, smul_eq_mul, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib,
    ← sum_mul, d.sum_one, one_mul, mul_sum]
  rw [sum_comm]
  congr 1
  · congr 1
    exact sum_congr rfl fun _ _ ↦ by ring
  · exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

/-- **The increasing concave order compares means.** If `(d, x)` is below `(e, y)`, then the mean
payoff of `(d, x)` is at most that of `(e, y)`. -/
theorem IncreasingConcaveLE.expect_le {d : FinDist α} {x : α → ℝ} {e : FinDist β} {y : β → ℝ}
    (h : IncreasingConcaveLE d x e y) : d.expect x ≤ e.expect y := by
  set T := ∑ a, |x a| + ∑ b, |y b|
  have hx : ∀ a, x a ≤ T := fun a ↦ (le_abs_self _).trans
    ((single_le_sum (fun i _ ↦ abs_nonneg (x i)) (mem_univ a)).trans
      (le_add_of_nonneg_right (sum_nonneg fun i _ ↦ abs_nonneg (y i))))
  have hy : ∀ b, y b ≤ T := fun b ↦ (le_abs_self _).trans
    ((single_le_sum (fun i _ ↦ abs_nonneg (y i)) (mem_univ b)).trans
      (le_add_of_nonneg_left (sum_nonneg fun i _ ↦ abs_nonneg (x i))))
  have := h T
  rw [expect_max_sub_eq e hy, expect_max_sub_eq d hx] at this
  linarith

/-- **Expected-utility characterization on a convex domain.** If both payoff ranges lie
in `I`, the increasing concave order is equivalent to the comparison of expected utilities
for functions that are increasing and concave on `I`. -/
theorem increasingConcaveLE_iff_expect_le_on {d : FinDist α} {x : α → ℝ} {e : FinDist β}
    {y : β → ℝ} {I : Set ℝ} (hI : Convex ℝ I) (hx : ∀ i, x i ∈ I) (hy : ∀ i, y i ∈ I) :
    IncreasingConcaveLE d x e y ↔
      ∀ u : ℝ → ℝ, MonotoneOn u I → ConcaveOn ℝ I u → d.expect (u ∘ x) ≤ e.expect (u ∘ y) := by
  constructor
  · intro h u hu hcu
    classical
    -- Decompose `-u` on the payoffs of both lotteries.
    let P : Finset ℝ := univ.image x ∪ univ.image y
    have hPI : (↑P : Set ℝ) ⊆ I := by
      intro z hz
      rcases mem_union.mp (show z ∈ P from hz) with h | h
      · obtain ⟨i, -, rfl⟩ := mem_image.mp h
        exact hx i
      · obtain ⟨i, -, rfl⟩ := mem_image.mp h
        exact hy i
    obtain ⟨a, c, w, hw, hrep, -, hanti⟩ := hcu.neg.exists_eq_affine_add_sum_hinge P hPI
    have ha : a ≤ 0 := hanti fun _ hp _ hq hpq ↦ neg_le_neg (hu (hPI hp) (hPI hq) hpq)
    have hu' : ∀ z ∈ P, u z = -c + -a * z - ∑ k ∈ P, w k * max (k - z) 0 := by
      intro z hz
      have := hrep z hz
      simp only [Pi.neg_apply] at this
      linarith
    have hdx : d.expect (u ∘ x) = d.expect
        (fun i ↦ -c + -a * x i - ∑ k ∈ P, w k * max (k - x i) 0) := by
      congr 1
      funext i
      exact hu' _ (mem_union_left _ (mem_image_of_mem x (mem_univ i)))
    have hey : e.expect (u ∘ y) = e.expect
        (fun i ↦ -c + -a * y i - ∑ k ∈ P, w k * max (k - y i) 0) := by
      congr 1
      funext i
      exact hu' _ (mem_union_right _ (mem_image_of_mem y (mem_univ i)))
    rw [hdx, hey, expect_affine_sub_sum_hinge, expect_affine_sub_sum_hinge]
    have hmean := mul_le_mul_of_nonneg_left h.expect_le (neg_nonneg.mpr ha)
    have hhinge : ∑ k ∈ P, w k * e.expect (fun i ↦ max (k - y i) 0) ≤
        ∑ k ∈ P, w k * d.expect (fun i ↦ max (k - x i) 0) :=
      sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (h k) (hw k)
    linarith
  · intro h t
    -- The utility `z ↦ -(t - z)⁺` is increasing and concave.
    have hconv : ConvexOn ℝ Set.univ (fun z : ℝ ↦ max (t - z) 0) :=
      ((convexOn_const t convex_univ).sub (concaveOn_id convex_univ)).sup
        (convexOn_const 0 convex_univ)
    have hle := h (fun z ↦ -max (t - z) 0)
      (fun _ _ _ _ hpq ↦ neg_le_neg (max_le_max (sub_le_sub_left hpq t) le_rfl))
      (hconv.neg.subset (Set.subset_univ _) hI)
    simp only [expect_eq_sum, smul_eq_mul, Function.comp_apply, mul_neg, sum_neg_distrib,
      neg_le_neg_iff] at hle
    simpa only [expect_eq_sum, smul_eq_mul] using hle

/-- **Expected-utility characterization of the increasing concave order.** The lottery `d` with
payoffs `x` is below `e` with payoffs `y` if and only if every increasing, concave utility
`u : ℝ → ℝ` has a weakly larger expectation under `(e, y)`. -/
theorem increasingConcaveLE_iff_expect_le {d : FinDist α} {x : α → ℝ} {e : FinDist β}
    {y : β → ℝ} :
    IncreasingConcaveLE d x e y ↔
      ∀ u : ℝ → ℝ, Monotone u → ConcaveOn ℝ Set.univ u → d.expect (u ∘ x) ≤ e.expect (u ∘ y) := by
  simpa only [monotoneOn_univ] using
    (increasingConcaveLE_iff_expect_le_on (d := d) (x := x) (e := e) (y := y) convex_univ
      (fun _ ↦ Set.mem_univ _) (fun _ ↦ Set.mem_univ _))

end MathEconLib.Probability.FinDist
