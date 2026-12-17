/-
Copyright (c) 2026 Bradford Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bradford Cowgill
-/
module

public import MathEconLib.Probability.FinDist.IncreasingConcave
public import MathEconLib.Probability.FinDist.Lorenz
import MathEconLib.Probability.FinDist.MixtureOrder

/-!
# Comparing finite Lorenz curves

Expected shortfalls determine the bottom-mass order, using fractional weights at a cutoff.
With equal means, the same shortfalls determine convex order because the affine part of the
finite hinge decomposition cancels in expectation. Positive means let us apply that comparison
to payoffs divided by their means, so the comparison also applies when the original means differ.

* `FinDist.increasingConcaveLE_iff_bottomMass_le`: increasing concave order is equivalent to
  pointwise bottom-mass order on `[0, 1]`.
* `FinDist.increasingConcaveLE_iff_expect_convex_ge`: at equal means, the lottery with higher
  bottom masses has smaller expectations of convex tests.
* `FinDist.lorenz_le_iff_expect_convex_normalized_ge`: for positive means, use each lottery's
  own mean to normalize the convex tests.
* `FinDist.lorenz_le_iff_expect_convex_ge`: at a common positive mean, use the original payoffs.
* `FinDist.lorenz_finMixture_le_lorenz_expect`: replacing each component by its mean raises
  the Lorenz curve when the common mean is positive.
-/

@[expose] public section

open Finset

namespace MathEconLib.Probability.FinDist

variable {α β : Type*} [Fintype α] [Fintype β]
  {d : FinDist α} {x : α → ℝ} {e : FinDist β} {y : β → ℝ}

/-- One finite lottery is below another in increasing concave order exactly when its bottom
mass is at most the other's at every mass level in `[0, 1]`. -/
theorem increasingConcaveLE_iff_bottomMass_le :
    IncreasingConcaveLE d x e y ↔
      ∀ p ∈ Set.Icc (0 : ℝ) 1, d.bottomMass x p ≤ e.bottomMass y p := by
  constructor
  · intro h p hp
    obtain ⟨t, hlo, hhi⟩ := d.exists_bottomMass_cutoff x hp
    rw [d.bottomMass_cutoff_eq x hlo hhi]
    exact (sub_le_sub_left (h t) (p * t)).trans (e.mul_sub_expect_hinge_le_bottomMass y hp t)
  · intro h t
    let p := e.probEvent {b | y b ≤ t}
    have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨e.probEvent_nonneg _, e.probEvent_le_one _⟩
    have hlo : e.probEvent {b | y b < t} ≤ p :=
      e.probEvent_mono fun b hb ↦ le_of_lt (show y b < t from hb)
    have hhi : p ≤ e.probEvent {b | y b ≤ t} := le_rfl
    have hh := (d.mul_sub_expect_hinge_le_bottomMass x hp t).trans (h p hp)
    rw [e.bottomMass_cutoff_eq y hlo hhi] at hh
    exact (sub_le_sub_iff_left (p * t)).mp hh

private theorem expect_affine_add_sum_hinge (d : FinDist α) (x : α → ℝ) (c a : ℝ)
    (P : Finset ℝ) (w : ℝ → ℝ) :
    d.expect (fun i ↦ c + (a * x i + ∑ k ∈ P, w k * max (k - x i) 0)) =
      c + (a * d.expect x + ∑ k ∈ P, w k * d.expect (fun i ↦ max (k - x i) 0)) := by
  rw [d.expect_const_add]
  change c + d.expect ((fun i ↦ a * x i) + fun i ↦ ∑ k ∈ P, w k * max (k - x i) 0) = _
  rw [d.expect_add, d.expect_finset_sum]
  exact congrArg₂ (fun m v : ℝ ↦ c + (m + v)) (d.expect_smul a x)
    (sum_congr rfl fun k _ ↦ d.expect_smul (w k) (fun i ↦ max (k - x i) 0))

/-- At equal means, the higher lottery in increasing concave order has smaller expectation of
every convex test. The payoff types may differ. -/
theorem increasingConcaveLE_iff_expect_convex_ge (hmean : d.expect x = e.expect y) :
    IncreasingConcaveLE d x e y ↔
      ∀ φ : ℝ → ℝ, ConvexOn ℝ Set.univ φ → e.expect (φ ∘ y) ≤ d.expect (φ ∘ x) := by
  constructor
  · intro h φ hφ
    classical
    let P := univ.image x ∪ univ.image y
    obtain ⟨a, c, w, hw, hrep, -, -⟩ :=
      hφ.exists_eq_affine_add_sum_hinge P (Set.subset_univ _)
    have hdx : φ ∘ x = fun i ↦ c + (a * x i + ∑ k ∈ P, w k * max (k - x i) 0) := by
      funext i
      rw [← add_assoc]
      exact hrep _ (mem_union_left _ (mem_image_of_mem x (mem_univ i)))
    have hey : φ ∘ y = fun i ↦ c + (a * y i + ∑ k ∈ P, w k * max (k - y i) 0) := by
      funext i
      rw [← add_assoc]
      exact hrep _ (mem_union_right _ (mem_image_of_mem y (mem_univ i)))
    rw [hdx, hey, expect_affine_add_sum_hinge, expect_affine_add_sum_hinge, hmean]
    apply add_le_add le_rfl (add_le_add le_rfl ?_)
    exact sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (h k) (hw k)
  · intro h t
    exact h (fun z ↦ max (t - z) 0)
      (((convexOn_const t convex_univ).sub (concaveOn_id convex_univ)).sup
        (convexOn_const 0 convex_univ))

private theorem bottomMass_div (d : FinDist α) (x : α → ℝ) {p c : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hc : 0 < c) :
    d.bottomMass (fun i ↦ x i / c) p = d.bottomMass x p / c := by
  have hsum (w : α → ℝ) :
      ∑ i, w i * (x i / c) = (∑ i, w i * x i) / c := by
    simp only [mul_div_assoc, sum_div]
  obtain ⟨w, hw, heq⟩ := d.exists_mem_partialWeights_bottomMass_eq x hp
  obtain ⟨v, hv, hev⟩ := d.exists_mem_partialWeights_bottomMass_eq (fun i ↦ x i / c) hp
  apply le_antisymm
  · rw [heq, ← hsum]
    exact d.bottomMass_le _ hw
  · rw [hev, hsum]
    exact div_le_div_of_nonneg_right (d.bottomMass_le x hv) hc.le

private theorem expect_div_self (d : FinDist α) (x : α → ℝ) (h : d.expect x ≠ 0) :
    d.expect (fun i ↦ x i / d.expect x) = 1 := by
  calc
    d.expect (fun i ↦ x i / d.expect x) = d.expect x / d.expect x := by
      rw [d.expect_eq_sum (fun i ↦ x i / d.expect x), d.expect_eq_sum x]
      simp only [smul_eq_mul, sum_div, mul_div_assoc]
    _ = 1 := div_self h

/-- For positive means, the higher Lorenz curve has smaller expectation of every convex test
after each payoff is divided by its own mean. This permits different positive means. -/
theorem lorenz_le_iff_expect_convex_normalized_ge (hx : 0 < d.expect x) (hy : 0 < e.expect y) :
    (∀ p ∈ Set.Icc (0 : ℝ) 1, d.lorenz x p ≤ e.lorenz y p) ↔
      ∀ φ : ℝ → ℝ, ConvexOn ℝ Set.univ φ →
        e.expect (fun b ↦ φ (y b / e.expect y)) ≤ d.expect (fun a ↦ φ (x a / d.expect x)) := by
  have hmean : d.expect (fun a ↦ x a / d.expect x) = e.expect (fun b ↦ y b / e.expect y) :=
    (expect_div_self d x hx.ne').trans (expect_div_self e y hy.ne').symm
  change _ ↔ ∀ φ : ℝ → ℝ, ConvexOn ℝ Set.univ φ →
    e.expect (φ ∘ fun b ↦ y b / e.expect y) ≤ d.expect (φ ∘ fun a ↦ x a / d.expect x)
  rw [← increasingConcaveLE_iff_expect_convex_ge hmean, increasingConcaveLE_iff_bottomMass_le]
  unfold lorenz
  exact forall_congr' fun p ↦ forall_congr' fun hp ↦ by
    rw [bottomMass_div d x hp hx, bottomMass_div e y hp hy]

/-- At a common positive mean, the higher Lorenz curve has smaller expectation of every convex
test of the original payoffs. -/
theorem lorenz_le_iff_expect_convex_ge (hx : 0 < d.expect x) (hmean : d.expect x = e.expect y) :
    (∀ p ∈ Set.Icc (0 : ℝ) 1, d.lorenz x p ≤ e.lorenz y p) ↔
      ∀ φ : ℝ → ℝ, ConvexOn ℝ Set.univ φ → e.expect (φ ∘ y) ≤ d.expect (φ ∘ x) := by
  rw [← increasingConcaveLE_iff_expect_convex_ge hmean, increasingConcaveLE_iff_bottomMass_le]
  unfold lorenz
  simp only [← hmean, div_le_div_iff_of_pos_right hx]

/-- For a finite mixture with positive mean, the weighted lottery of component means has a
weakly higher Lorenz curve. Both lotteries have the same mean by `FinDist.expect_finMixture`. -/
theorem lorenz_finMixture_le_lorenz_expect (weights : FinDist β) (components : β → FinDist α)
    (x : α → ℝ) (hμ : 0 < (weights.finMixture components).expect x)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (weights.finMixture components).lorenz x p ≤
      weights.lorenz (fun b ↦ (components b).expect x) p := by
  have hmean := expect_finMixture weights components x
  unfold lorenz
  rw [← hmean, div_le_div_iff_of_pos_right hμ]
  exact increasingConcaveLE_iff_bottomMass_le.mp
    (increasingConcaveLE_finMixture_expect weights components x) p hp

end MathEconLib.Probability.FinDist
