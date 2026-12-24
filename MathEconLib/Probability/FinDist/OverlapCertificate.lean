/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.ConditionalOn
public import MathEconLib.Probability.FinDist.Expect
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Restricted-overlap coverage certificates

A finite family of events, indexed by a selected set `S`, covers some event `U` (for example
the union of the family). How large must `U` be, when only the event probabilities and their
pairwise overlaps are known? The classical second-moment inequality (the Chung–Erdős
inequality, a weighted Cauchy–Schwarz bound) answers: for any real weights `w`,

`(∑ i ∈ S, w i * Pr(E i))² ≤ Pr(U) * ∑ i ∈ S, ∑ j ∈ S, w i * w j * Pr(E i ∩ E j)`.

The proof applies Cauchy–Schwarz to `X = ∑ w i 1_{E i}` and `1_U`; `X` vanishes off `U` whatever
the signs of the weights, so no sign condition is needed here.

The economic interface is a *row cap*. If every selected event has probability at least `μ ≥ 0`
and the overlaps in each row satisfy `∑ j ∈ S, w j * Pr(E i ∩ E j) ≤ C` with `C > 0`, then

`(∑ i ∈ S, w i) * μ² / C ≤ Pr(U)` (for nonnegative weights),

and with unit weights `|S| * μ² / C ≤ Pr(U)`. The hypothesis `μ ≥ 0` cannot be dropped: for
`μ < 0` the probability floor is vacuous while the bound is positive.

Disjoint clusters of identical events attain the certificate with equality, so the row cap is
the right currency for redundancy. In particular, `m` identical events of probability `μ` cover
exactly `μ`; the row cap `m * μ` returns `μ` while the coverage `1 - (1 - μ)^m` that an
independence assumption would predict is strictly larger.

Weights that solve the overlap system `∑ j ∈ S, w j * Pr(E i ∩ E j) = Pr(E i)` give the
certificate `∑ w i * Pr(E i) ≤ Pr(U)`, and this value dominates the certificate of every other
weighting.

## Main statements

* `FinDist.expect_sq_le_probEvent_mul_expect_sq`: Cauchy–Schwarz against the indicator of an
  event outside which the function vanishes.
* `FinDist.sq_sum_mul_probEvent_le`: the weighted second-moment certificate for a covering event.
* `FinDist.sq_sum_mul_probEvent_div_le`: the overlap-sum form, `(∑ w Pr)² / overlap ≤ Pr(U)`.
* `FinDist.sum_mul_sq_div_le_probEvent_of_row_le`: the weighted row-cap certificate.
* `FinDist.card_mul_sq_div_le_probEvent_of_row_le`: the unit-weight row-cap certificate.
* `FinDist.sq_sum_probEvent_eq_of_clusters`: disjoint clusters of identical events give equality.
* `FinDist.probEvent_lt_one_sub_prod_of_identical`: identical events defeat
  independence-based coverage.
* `FinDist.sum_mul_probEvent_le_of_row_le_probEvent`: the self-consistent weight certificate.
* `FinDist.sq_sum_mul_probEvent_le_of_overlap_system`: solutions of the overlap system dominate
  every other weighting.

## Tags

probability, coverage, second moment, Cauchy–Schwarz, overlap, redundancy
-/

@[expose] public section

open BigOperators Finset Function

namespace MathEconLib.Probability
namespace FinDist

variable {α : Type*} [Fintype α]

/-! ### Moment forms -/

/-- Event probability is the expectation of its `0/1` indicator. -/
lemma probEvent_eq_expect_indicator (d : FinDist α) (e : Set α) [DecidablePred (· ∈ e)] :
    d.probEvent e = d.expect (fun x ↦ if x ∈ e then (1 : ℝ) else 0) := by
  rw [probEvent_eq_sum_ite, expect_eq_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ e
  · rw [ite_eq_left hx, ite_eq_left hx, smul_eq_mul, mul_one, pmf_eq_coe]
  · rw [ite_eq_right hx, ite_eq_right hx, smul_eq_mul, mul_zero]

/-- Events with the same points have the same probability, whatever their decidability
instances. -/
lemma probEvent_congr (d : FinDist α) {s t : Set α} [DecidablePred (· ∈ s)]
    [DecidablePred (· ∈ t)] (h : ∀ x, x ∈ s ↔ x ∈ t) : d.probEvent s = d.probEvent t := by
  rw [probEvent_eq_sum_ite, probEvent_eq_sum_ite]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ s
  · rw [ite_eq_left hx, ite_eq_left ((h x).1 hx)]
  · rw [ite_eq_right hx, ite_eq_right fun ht ↦ hx ((h x).2 ht)]

/-- An event and its complement have probabilities adding to one. -/
lemma probEvent_add_probEvent_of_compl (d : FinDist α) {s t : Set α} [DecidablePred (· ∈ s)]
    [DecidablePred (· ∈ t)] (h : ∀ x, x ∈ t ↔ x ∉ s) :
    d.probEvent s + d.probEvent t = 1 := by
  rw [probEvent_eq_sum_ite, probEvent_eq_sum_ite, ← Finset.sum_add_distrib, ← d.sum_one]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ s
  · rw [ite_eq_left hx, ite_eq_right fun ht ↦ (h x).1 ht hx, add_zero, pmf_eq_coe]
  · rw [ite_eq_right hx, ite_eq_left ((h x).2 hx), zero_add, pmf_eq_coe]

/-- Real expectations satisfy Cauchy–Schwarz. -/
lemma expect_mul_sq_le (d : FinDist α) (f g : α → ℝ) :
    d.expect (fun x ↦ f x * g x) ^ 2 ≤
      d.expect (fun x ↦ f x ^ 2) * d.expect (fun x ↦ g x ^ 2) := by
  simp only [expect_eq_sum, smul_eq_mul]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun x _ ↦ mul_nonneg (d.nonneg x) (sq_nonneg _))
    (fun x _ ↦ mul_nonneg (d.nonneg x) (sq_nonneg _)) (fun x _ ↦ le_of_eq ?_)
  ring

/-- **Restricted Cauchy–Schwarz.** A real function vanishing off `U` has squared mean at most
`Pr(U)` times its second moment. -/
theorem expect_sq_le_probEvent_mul_expect_sq (d : FinDist α) (U : Set α)
    [DecidablePred (· ∈ U)] (f : α → ℝ) (hf : ∀ x, x ∉ U → f x = 0) :
    d.expect f ^ 2 ≤ d.probEvent U * d.expect (fun x ↦ f x ^ 2) := by
  have hfu : f = fun x ↦ (if x ∈ U then (1 : ℝ) else 0) * f x := by
    funext x
    by_cases hx : x ∈ U
    · rw [ite_eq_left hx, one_mul]
    · rw [ite_eq_right hx, zero_mul, hf x hx]
  have hsq : (fun x ↦ (if x ∈ U then (1 : ℝ) else 0) ^ 2) =
      fun x ↦ if x ∈ U then (1 : ℝ) else 0 := by
    funext x
    by_cases hx : x ∈ U
    · rw [ite_eq_left hx, one_pow]
    · rw [ite_eq_right hx, zero_pow two_ne_zero]
  calc d.expect f ^ 2
      = d.expect (fun x ↦ (if x ∈ U then (1 : ℝ) else 0) * f x) ^ 2 := by rw [← hfu]
    _ ≤ d.expect (fun x ↦ (if x ∈ U then (1 : ℝ) else 0) ^ 2) *
          d.expect (fun x ↦ f x ^ 2) := d.expect_mul_sq_le _ _
    _ = d.probEvent U * d.expect (fun x ↦ f x ^ 2) := by
          rw [hsq, probEvent_eq_expect_indicator]

/-- A function equal to `t` on `U` and `0` off `U` attains restricted Cauchy–Schwarz. -/
theorem expect_sq_eq_probEvent_mul_expect_sq_of_eq_indicator (d : FinDist α) (U : Set α)
    [DecidablePred (· ∈ U)] (f : α → ℝ) (t : ℝ)
    (hf : ∀ x, f x = t * if x ∈ U then (1 : ℝ) else 0) :
    d.expect f ^ 2 = d.probEvent U * d.expect (fun x ↦ f x ^ 2) := by
  have h1 : d.expect f = t * d.probEvent U := by
    rw [probEvent_eq_expect_indicator]
    simp only [expect_eq_sum, smul_eq_mul, hf, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  have h2 : d.expect (fun x ↦ f x ^ 2) = t ^ 2 * d.probEvent U := by
    rw [probEvent_eq_expect_indicator]
    simp only [expect_eq_sum, smul_eq_mul, hf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ U
    · rw [ite_eq_left hx]; ring
    · rw [ite_eq_right hx]; ring
  rw [h1, h2]
  ring

/-! ### Event families -/

section Family

variable {ι : Type*} (d : FinDist α) (S : Finset ι) (E : ι → Set α)
  [∀ i, DecidablePred (· ∈ E i)]

/-- The weighted first moment of a family is the mean of the weighted count
`X = ∑ i ∈ S, w i 1_{E i}`. -/
lemma sum_mul_probEvent_eq_expect (w : ι → ℝ) :
    ∑ i ∈ S, w i * d.probEvent (E i) =
      d.expect (fun x ↦ ∑ i ∈ S, w i * if x ∈ E i then (1 : ℝ) else 0) := by
  simp only [probEvent_eq_expect_indicator, expect_eq_sum, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The weighted pairwise overlap is the cross moment of the two weighted counts. -/
lemma sum_sum_mul_probEvent_inter_eq_expect (v w : ι → ℝ) :
    ∑ i ∈ S, ∑ j ∈ S, v i * w j * d.probEvent (E i ∩ E j) =
      d.expect (fun x ↦ (∑ i ∈ S, v i * if x ∈ E i then (1 : ℝ) else 0) *
        ∑ j ∈ S, w j * if x ∈ E j then (1 : ℝ) else 0) := by
  have hind : ∀ i j x, (if x ∈ E i ∩ E j then (1 : ℝ) else 0) =
      (if x ∈ E i then (1 : ℝ) else 0) * if x ∈ E j then (1 : ℝ) else 0 := by
    intro i j x
    by_cases hi : x ∈ E i <;> by_cases hj : x ∈ E j <;>
      simp [hi, hj, Set.mem_inter_iff]
  calc ∑ i ∈ S, ∑ j ∈ S, v i * w j * d.probEvent (E i ∩ E j)
      = ∑ i ∈ S, ∑ j ∈ S, ∑ x, d.pmf x * ((v i * if x ∈ E i then (1 : ℝ) else 0) *
          (w j * if x ∈ E j then (1 : ℝ) else 0)) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [probEvent_eq_expect_indicator, expect_eq_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [hind, smul_eq_mul]
        ring
    _ = ∑ i ∈ S, ∑ x, ∑ j ∈ S, d.pmf x * ((v i * if x ∈ E i then (1 : ℝ) else 0) *
          (w j * if x ∈ E j then (1 : ℝ) else 0)) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ x, ∑ i ∈ S, ∑ j ∈ S, d.pmf x * ((v i * if x ∈ E i then (1 : ℝ) else 0) *
          (w j * if x ∈ E j then (1 : ℝ) else 0)) := Finset.sum_comm
    _ = _ := by
        rw [expect_eq_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [smul_eq_mul, Finset.sum_mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm

/-- The weighted pairwise overlap is the second moment of the weighted count. -/
lemma sum_sum_mul_probEvent_inter_eq_expect_sq (w : ι → ℝ) :
    ∑ i ∈ S, ∑ j ∈ S, w i * w j * d.probEvent (E i ∩ E j) =
      d.expect (fun x ↦ (∑ i ∈ S, w i * if x ∈ E i then (1 : ℝ) else 0) ^ 2) := by
  rw [d.sum_sum_mul_probEvent_inter_eq_expect S E w w]
  simp only [sq]

/-- The weighted pairwise overlap is nonnegative, being a second moment. -/
lemma sum_sum_mul_probEvent_inter_nonneg (w : ι → ℝ) :
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, w i * w j * d.probEvent (E i ∩ E j) := by
  rw [d.sum_sum_mul_probEvent_inter_eq_expect_sq S E w]
  exact expect_nonneg _ _ fun _ ↦ sq_nonneg _

variable (U : Set α) [DecidablePred (· ∈ U)]

/-- **Restricted-overlap certificate** (the weighted second-moment, or Chung–Erdős, inequality).
For every event `U` containing each selected `E i` and all real weights `w`,
`(∑ w i Pr(E i))² ≤ Pr(U) * ∑∑ w i w j Pr(E i ∩ E j)`. -/
theorem sq_sum_mul_probEvent_le (hU : ∀ i ∈ S, E i ⊆ U) (w : ι → ℝ) :
    (∑ i ∈ S, w i * d.probEvent (E i)) ^ 2 ≤
      d.probEvent U * ∑ i ∈ S, ∑ j ∈ S, w i * w j * d.probEvent (E i ∩ E j) := by
  rw [d.sum_mul_probEvent_eq_expect S E w, d.sum_sum_mul_probEvent_inter_eq_expect_sq S E w]
  refine d.expect_sq_le_probEvent_mul_expect_sq U _ fun x hx ↦ Finset.sum_eq_zero fun i hi ↦ ?_
  rw [ite_eq_right fun h ↦ hx (hU i hi h), mul_zero]

/-- The certificate for the union of the selected events. -/
theorem sq_sum_mul_probEvent_le_union [DecidablePred (· ∈ ⋃ i ∈ S, E i)] (w : ι → ℝ) :
    (∑ i ∈ S, w i * d.probEvent (E i)) ^ 2 ≤
      d.probEvent (⋃ i ∈ S, E i) * ∑ i ∈ S, ∑ j ∈ S, w i * w j * d.probEvent (E i ∩ E j) :=
  sq_sum_mul_probEvent_le d S E _ (fun i hi _ hx ↦ Set.mem_iUnion₂.2 ⟨i, hi, hx⟩) w

/-- **Overlap-sum form.** The squared weighted first moment divided by the weighted overlap is a
lower bound for the covered probability. With Lean's `x / 0 = 0` this needs no positivity
hypothesis: a zero overlap forces a zero first moment. -/
theorem sq_sum_mul_probEvent_div_le (hU : ∀ i ∈ S, E i ⊆ U) (w : ι → ℝ) :
    (∑ i ∈ S, w i * d.probEvent (E i)) ^ 2 /
        (∑ i ∈ S, ∑ j ∈ S, w i * w j * d.probEvent (E i ∩ E j)) ≤ d.probEvent U := by
  rcases (d.sum_sum_mul_probEvent_inter_nonneg S E w).eq_or_lt with h | h
  · rw [← h, div_zero]
    exact d.probEvent_nonneg U
  · rw [div_le_iff₀ h]
    exact d.sq_sum_mul_probEvent_le S E U hU w

/-- **Weighted row-cap certificate.** With nonnegative weights, probability floor `μ ≥ 0`, and
row cap `∑ j ∈ S, w j Pr(E i ∩ E j) ≤ C` with `C > 0`, the covered probability is at least
`(∑ w) μ² / C`. -/
theorem sum_mul_sq_div_le_probEvent_of_row_le (hU : ∀ i ∈ S, E i ⊆ U) (w : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) {μ C : ℝ} (hμ : 0 ≤ μ) (hC : 0 < C)
    (hp : ∀ i ∈ S, μ ≤ d.probEvent (E i))
    (hrow : ∀ i ∈ S, ∑ j ∈ S, w j * d.probEvent (E i ∩ E j) ≤ C) :
    (∑ i ∈ S, w i) * μ ^ 2 / C ≤ d.probEvent U := by
  set W := ∑ i ∈ S, w i with hWdef
  have hW : 0 ≤ W := Finset.sum_nonneg hw
  have hA : μ * W ≤ ∑ i ∈ S, w i * d.probEvent (E i) := by
    rw [hWdef, Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi ↦ by
      rw [mul_comm μ]
      exact mul_le_mul_of_nonneg_left (hp i hi) (hw i hi)
  have hB : ∑ i ∈ S, ∑ j ∈ S, w i * w j * d.probEvent (E i ∩ E j) ≤ W * C := by
    calc ∑ i ∈ S, ∑ j ∈ S, w i * w j * d.probEvent (E i ∩ E j)
        = ∑ i ∈ S, w i * ∑ j ∈ S, w j * d.probEvent (E i ∩ E j) := by
          simp only [Finset.mul_sum, mul_assoc]
      _ ≤ ∑ i ∈ S, w i * C :=
          Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hrow i hi) (hw i hi)
      _ = W * C := by rw [hWdef, Finset.sum_mul]
  have hmain := d.sq_sum_mul_probEvent_le S E U hU w
  have hPU := d.probEvent_nonneg U
  have hsq : (μ * W) ^ 2 ≤ d.probEvent U * (W * C) :=
    calc (μ * W) ^ 2 ≤ (∑ i ∈ S, w i * d.probEvent (E i)) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hμ hW) hA 2
      _ ≤ _ := hmain
      _ ≤ d.probEvent U * (W * C) := mul_le_mul_of_nonneg_left hB hPU
  rw [div_le_iff₀ hC]
  rcases hW.eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]
    exact mul_nonneg hPU hC.le
  · nlinarith [hsq, hpos]

/-- **Row-cap certificate.** If each selected event has probability at least `μ ≥ 0` and each
row of overlaps sums to at most `C > 0`, the covered probability is at least `|S| μ² / C`. -/
theorem card_mul_sq_div_le_probEvent_of_row_le (hU : ∀ i ∈ S, E i ⊆ U) {μ C : ℝ}
    (hμ : 0 ≤ μ) (hC : 0 < C) (hp : ∀ i ∈ S, μ ≤ d.probEvent (E i))
    (hrow : ∀ i ∈ S, ∑ j ∈ S, d.probEvent (E i ∩ E j) ≤ C) :
    (S.card : ℝ) * μ ^ 2 / C ≤ d.probEvent U := by
  have h := d.sum_mul_sq_div_le_probEvent_of_row_le S E U hU (fun _ ↦ (1 : ℝ))
    (fun _ _ ↦ zero_le_one) hμ hC hp (fun i hi ↦ by simpa only [one_mul] using hrow i hi)
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using h

/-- **Self-consistent weights.** If nonnegative weights satisfy
`∑ j ∈ S, w j Pr(E i ∩ E j) ≤ Pr(E i)` on every selected row, the weighted first moment is a
lower bound for the covered probability. -/
theorem sum_mul_probEvent_le_of_row_le_probEvent (hU : ∀ i ∈ S, E i ⊆ U) (w : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hrow : ∀ i ∈ S, ∑ j ∈ S, w j * d.probEvent (E i ∩ E j) ≤ d.probEvent (E i)) :
    ∑ i ∈ S, w i * d.probEvent (E i) ≤ d.probEvent U := by
  set A := ∑ i ∈ S, w i * d.probEvent (E i) with hAdef
  have hB : ∑ i ∈ S, ∑ j ∈ S, w i * w j * d.probEvent (E i ∩ E j) ≤ A := by
    calc ∑ i ∈ S, ∑ j ∈ S, w i * w j * d.probEvent (E i ∩ E j)
        = ∑ i ∈ S, w i * ∑ j ∈ S, w j * d.probEvent (E i ∩ E j) := by
          simp only [Finset.mul_sum, mul_assoc]
      _ ≤ A := Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hrow i hi) (hw i hi)
  have hPU := d.probEvent_nonneg U
  have h : A ^ 2 ≤ d.probEvent U * A :=
    (d.sq_sum_mul_probEvent_le S E U hU w).trans (mul_le_mul_of_nonneg_left hB hPU)
  rcases le_or_gt A 0 with hA | hA
  · exact hA.trans hPU
  · nlinarith [h, hA]

/-- **Overlap-system weights dominate.** If `w` solves the overlap system
`∑ j ∈ S, w j Pr(E i ∩ E j) = Pr(E i)` on `S`, then for every weighting `v` the certificate
`(∑ v Pr)² / ∑∑ v v Pr(∩)` is at most `∑ w Pr`. Stated multiplicatively. -/
theorem sq_sum_mul_probEvent_le_of_overlap_system (w v : ι → ℝ)
    (hsys : ∀ i ∈ S, ∑ j ∈ S, w j * d.probEvent (E i ∩ E j) = d.probEvent (E i)) :
    (∑ i ∈ S, v i * d.probEvent (E i)) ^ 2 ≤
      (∑ i ∈ S, ∑ j ∈ S, v i * v j * d.probEvent (E i ∩ E j)) *
        ∑ i ∈ S, w i * d.probEvent (E i) := by
  have hv : ∑ i ∈ S, v i * d.probEvent (E i) =
      ∑ i ∈ S, ∑ j ∈ S, v i * w j * d.probEvent (E i ∩ E j) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← hsys i hi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hw : ∑ i ∈ S, w i * d.probEvent (E i) =
      ∑ i ∈ S, ∑ j ∈ S, w i * w j * d.probEvent (E i ∩ E j) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← hsys i hi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hv, hw, d.sum_sum_mul_probEvent_inter_eq_expect S E v w,
    d.sum_sum_mul_probEvent_inter_eq_expect_sq S E v,
    d.sum_sum_mul_probEvent_inter_eq_expect_sq S E w]
  exact d.expect_mul_sq_le _ _

end Family

/-! ### Sharpness: disjoint clusters of identical events -/

section Clusters

variable {κ : Type*} [Fintype κ] (d : FinDist α) (A : κ → Set α) [∀ c, DecidablePred (· ∈ A c)]
  (U : Set α) [DecidablePred (· ∈ U)]

omit [Fintype α] in
/-- On disjoint events covering exactly `U`, the cluster indicators add up to the indicator
of `U`. -/
lemma sum_indicator_eq_indicator_of_pairwise_disjoint (hA : Pairwise (Disjoint on A))
    (hU : ∀ x, x ∈ U ↔ ∃ c, x ∈ A c) (x : α) :
    ∑ c, (if x ∈ A c then (1 : ℝ) else 0) = if x ∈ U then (1 : ℝ) else 0 := by
  by_cases hx : x ∈ U
  · obtain ⟨c, hc⟩ := (hU x).1 hx
    rw [ite_eq_left hx,
      Finset.sum_eq_single c (fun b _ hb ↦ ?_) (fun h ↦ (h (Finset.mem_univ c)).elim),
      ite_eq_left hc]
    have hd : Disjoint (A b) (A c) := hA hb
    rw [ite_eq_right]
    exact fun hb' ↦ Set.disjoint_left.1 hd hb' hc
  · rw [ite_eq_right hx]
    exact Finset.sum_eq_zero fun c _ ↦ ite_eq_right fun hc ↦ hx ((hU x).2 ⟨c, hc⟩)

/-- Disjoint events covering `U` add up to `Pr(U)`. -/
lemma sum_probEvent_eq_of_pairwise_disjoint (hA : Pairwise (Disjoint on A))
    (hU : ∀ x, x ∈ U ↔ ∃ c, x ∈ A c) :
    ∑ c, d.probEvent (A c) = d.probEvent U := by
  have h := d.sum_mul_probEvent_eq_expect Finset.univ A (fun _ ↦ (1 : ℝ))
  simp only [one_mul] at h
  rw [h, probEvent_eq_expect_indicator]
  congr 1
  funext x
  exact sum_indicator_eq_indicator_of_pairwise_disjoint A U hA hU x

/-- **Clusters attain the certificate.** Take `m` identical copies of each of finitely many
pairwise disjoint events covering `U`. Then the unit-weight second-moment certificate holds
with equality: `(∑ Pr)² = Pr(U) * ∑∑ Pr(∩)`. -/
theorem sq_sum_probEvent_eq_of_clusters (m : ℕ) (hA : Pairwise (Disjoint on A))
    (hU : ∀ x, x ∈ U ↔ ∃ c, x ∈ A c) :
    (∑ p : κ × Fin m, d.probEvent (A p.1)) ^ 2 =
      d.probEvent U * ∑ p : κ × Fin m, ∑ q : κ × Fin m, d.probEvent (A p.1 ∩ A q.1) := by
  have h1 := d.sum_mul_probEvent_eq_expect Finset.univ (fun p : κ × Fin m ↦ A p.1)
    (fun _ ↦ (1 : ℝ))
  have h2 := d.sum_sum_mul_probEvent_inter_eq_expect_sq Finset.univ (fun p : κ × Fin m ↦ A p.1)
    (fun _ ↦ (1 : ℝ))
  simp only [one_mul] at h1 h2
  rw [h1, h2]
  refine d.expect_sq_eq_probEvent_mul_expect_sq_of_eq_indicator U _ (m : ℝ) fun x ↦ ?_
  have hinner : ∀ c : κ, ∑ _r : Fin m, (if x ∈ A c then (1 : ℝ) else 0) =
      m * if x ∈ A c then (1 : ℝ) else 0 := fun c ↦ by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change ∑ p : κ × Fin m, (if x ∈ A p.1 then (1 : ℝ) else 0) = _
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_congr rfl fun c _ ↦ hinner c).trans ?_
  rw [← Finset.mul_sum, sum_indicator_eq_indicator_of_pairwise_disjoint A U hA hU x]

/-- In a cluster family each row of overlaps sums to `m * Pr(A c)`: the copies in the same
cluster contribute fully and the other clusters contribute nothing. -/
lemma sum_probEvent_inter_eq_of_clusters (m : ℕ) (hA : Pairwise (Disjoint on A)) (c : κ) :
    ∑ q : κ × Fin m, d.probEvent (A c ∩ A q.1) = m * d.probEvent (A c) := by
  have hinner : ∀ b : κ, ∑ _r : Fin m, d.probEvent (A c ∩ A b) =
      m * d.probEvent (A c ∩ A b) := fun b ↦ by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_congr rfl fun b _ ↦ hinner b).trans ?_
  rw [← Finset.mul_sum, Finset.sum_eq_single c (fun b _ hb ↦ ?_)
    (fun h ↦ (h (Finset.mem_univ c)).elim)]
  · congr 1
    exact d.probEvent_congr fun x ↦ by rw [Set.mem_inter_iff, and_self]
  · have hd : Disjoint (A c) (A b) := hA (Ne.symm hb)
    rw [probEvent_eq_sum_filter]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hx).2
    exact (Set.disjoint_left.1 hd h1 h2).elim

/-- **Row cap is exact on equal clusters.** For `k` disjoint clusters of `m` identical events,
each of probability `μ > 0`, the row cap is `m * μ` and the row-cap certificate
`|S| μ² / (m μ)` equals `Pr(U)`. -/
theorem card_mul_sq_div_eq_probEvent_of_clusters (m : ℕ) (hm : 0 < m)
    (hA : Pairwise (Disjoint on A)) (hU : ∀ x, x ∈ U ↔ ∃ c, x ∈ A c) {μ : ℝ} (hμ : 0 < μ)
    (hp : ∀ c, d.probEvent (A c) = μ) :
    (Fintype.card (κ × Fin m) : ℝ) * μ ^ 2 / (m * μ) = d.probEvent U := by
  rw [← d.sum_probEvent_eq_of_pairwise_disjoint A U hA hU]
  simp only [hp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [div_eq_iff (mul_ne_zero hm'.ne' hμ.ne')]
  ring

end Clusters

section Identical

variable (d : FinDist α)

/-- **Identical events defeat independence-based coverage.** For `m ≥ 2` copies of one event
of probability strictly between `0` and `1`, the covered probability equals that probability,
strictly below the value `1 - ∏ (1 - Pr(E i))` that an independence assumption assigns to the
union. -/
theorem probEvent_lt_one_sub_prod_of_identical {m : ℕ} (hm : 2 ≤ m) (E : Fin m → Set α)
    [∀ i, DecidablePred (· ∈ E i)] (e : Set α) [DecidablePred (· ∈ e)]
    (hE : ∀ i x, x ∈ E i ↔ x ∈ e) (U : Set α) [DecidablePred (· ∈ U)]
    (hU : ∀ x, x ∈ U ↔ ∃ i, x ∈ E i) (h0 : 0 < d.probEvent e) (h1 : d.probEvent e < 1) :
    d.probEvent U < 1 - ∏ i, (1 - d.probEvent (E i)) := by
  have hUe : d.probEvent U = d.probEvent e := d.probEvent_congr fun x ↦ by
    rw [hU]
    exact ⟨fun ⟨i, hi⟩ ↦ (hE i x).1 hi, fun hx ↦ ⟨⟨0, by omega⟩, (hE _ x).2 hx⟩⟩
  have hEe : ∀ i, d.probEvent (E i) = d.probEvent e := fun i ↦ d.probEvent_congr (hE i)
  simp only [hEe, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpow : (1 - d.probEvent e) ^ m < 1 - d.probEvent e :=
    pow_lt_self_of_lt_one₀ (by linarith) (by linarith) (by omega)
  rw [hUe]
  linarith

end Identical

end FinDist
end MathEconLib.Probability
