/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
-/
module

public import MathEconLib.Probability.FinDist.ConditionalExpect
public import MathEconLib.Probability.FinDist.Map
import MathEconLib.Probability.FinDist.CauchySchwarz
import MathEconLib.Probability.FinDist.ConditionalProjection
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Second moments under coarsening of a finite classification

An observer sees only the label `c j`, and replaces a statistic at `j` by its mean
conditional on that label. The coarser population has distribution `μ.map c`.
No label needs positive mass: on a null fiber `conditionalOnOrSelf` returns the
original distribution, and that fiber contributes zero to each coarse moment.

* `FinDist.expect_mul_sub_fiberMean`: the cross moment lost equals the cross
  moment of the two within-label residuals. This quantity can have either sign.
* `FinDist.expect_sq_fiberMean_eq_iff`: the second moment is preserved exactly
  when the statistic agrees within each fiber on the support of the population.
* `FinDist.groupMeanGap_sub_fiberMean`: applied to group shares and a common
  wage schedule, the same decomposition gives the error in the composition gap.
  For this interpretation the shares lie in the unit interval. Only the two
  aggregate masses need be positive for the algebraic identity.

* `FinDist.expect_mul_sub_fiberMean_sq_le` and `FinDist.groupMeanGap_sub_fiberMean_sq_le`
  bound squared errors by the two second-moment losses, with the appropriate normalization.
  The corresponding equality criteria use proportionality only on the positive support.

Since means are preserved, the second-moment loss is also the variance loss.
For example, for a group share with mean `r ∈ (0,1)`, dividing this loss by
`r * (1 - r)` gives the drop in the normalized between-occupation variance.
-/

public section

namespace MathEconLib.Probability.FinDist

variable {J K : Type*} [Fintype J] (μ : FinDist J) [Fintype K] [DecidableEq K]
  (c : J → K) (p y : J → ℝ)

/-- Pooling a statistic preserves its pairing with any function of the label. -/
theorem expect_mul_fiberMean (b : K → ℝ) :
    μ.expect (fun j ↦ p j * b (c j)) =
      (μ.map c).expect (fun k ↦ (μ.conditionalOnOrSelf {j | c j = k}).expect p * b k) := by
  rw [expect_map]
  simpa only [Function.comp_def, mul_comm] using
    (μ.isFiberMean_conditionalOnOrSelf c p).expect_mul_eq b

/-- Averaging the conditional means over labels recovers the original mean. -/
theorem expect_fiberMean :
    (μ.map c).expect (fun k ↦ (μ.conditionalOnOrSelf {j | c j = k}).expect p) =
      μ.expect p := by
  simpa only [mul_one] using (μ.expect_mul_fiberMean c p (fun _ ↦ 1)).symm

/-- Loss of the cross moment is the expected product of within-fiber residuals. -/
theorem expect_mul_sub_fiberMean :
    let P := fun k ↦ (μ.conditionalOnOrSelf {j | c j = k}).expect p
    let Y := fun k ↦ (μ.conditionalOnOrSelf {j | c j = k}).expect y
    μ.expect (fun j ↦ p j * y j) - (μ.map c).expect (fun k ↦ P k * Y k) =
      μ.expect (fun j ↦ (p j - P (c j)) * (y j - Y (c j))) := by
  intro P Y
  rw [expect_map]
  exact (μ.isFiberMean_conditionalOnOrSelf c p).expect_residual_mul_residual
    (μ.isFiberMean_conditionalOnOrSelf c y)

/-- Loss of the second moment is the mean squared within-fiber residual. -/
theorem expect_sq_sub_fiberMean :
    let P := fun k ↦ (μ.conditionalOnOrSelf {j | c j = k}).expect p
    μ.expect (fun j ↦ p j ^ 2) - (μ.map c).expect (fun k ↦ P k ^ 2) =
      μ.expect (fun j ↦ (p j - P (c j)) ^ 2) := by
  simpa only [sq] using μ.expect_mul_sub_fiberMean c p p

/-- The second moment cannot increase when labels are pooled. -/
theorem expect_sq_fiberMean_le :
    (μ.map c).expect (fun k ↦ ((μ.conditionalOnOrSelf {j | c j = k}).expect p) ^ 2) ≤
      μ.expect (fun j ↦ p j ^ 2) := by
  rw [← sub_nonneg, μ.expect_sq_sub_fiberMean c p]
  exact μ.expect_nonneg _ fun _ ↦ sq_nonneg _

/-- Equality requires constancy only on positive-mass points of each fiber. -/
theorem expect_sq_fiberMean_eq_iff :
    (μ.map c).expect (fun k ↦ ((μ.conditionalOnOrSelf {j | c j = k}).expect p) ^ 2) =
      μ.expect (fun j ↦ p j ^ 2) ↔
        ∀ i j, 0 < μ.pmf i → 0 < μ.pmf j → c i = c j → p i = p j := by
  let P := fun k ↦ (μ.conditionalOnOrSelf {j | c j = k}).expect p
  rw [eq_comm, ← sub_eq_zero, μ.expect_sq_sub_fiberMean c p]
  refine (μ.expect_sq_sub_eq_zero_iff p (P ∘ c)).trans ?_
  constructor
  · intro h i j hi hj hc
    exact (h i hi).trans ((congrArg P hc).trans (h j hj).symm)
  · intro h j hj
    let A := {k | c k = c j}
    have hm : 0 < μ.probEvent A := hj.trans_le (μ.pmf_le_probEvent A (x := j) rfl)
    have hw (f : J → ℝ) : μ.probEvent A * (μ.conditionalOnOrSelf A).expect f =
        μ.expect (fun k ↦ if k ∈ A then f k else 0) :=
      μ.probEvent_smul_expect_conditionalOnOrSelf A f
    change p j = (μ.conditionalOnOrSelf A).expect p
    apply mul_left_cancel₀ hm.ne'
    calc
      _ = μ.probEvent A * (μ.conditionalOnOrSelf A).expect (fun _ ↦ p j) := by
        rw [expect_const]
      _ = _ := by
        rw [hw, hw, expect_eq_sum, expect_eq_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rcases (μ.nonneg k).eq_or_lt with hk | hk
        · simp only [← hk, zero_smul]
        · split_ifs with ha
          · rw [h k j hk hj ha]
          · rfl

/-- Change in the group mean gap under a common schedule. With `p` a group's share in
each occupation and `y` the common wage, these are the fine and pooled differences
of the two groups' mean wages. There is no assumption of within-cell independence. -/
theorem groupMeanGap_sub_fiberMean (hr : 0 < μ.expect p) (hu : μ.expect p < 1) :
    let r := μ.expect p
    let P := fun k ↦ (μ.conditionalOnOrSelf {j | c j = k}).expect p
    let Y := fun k ↦ (μ.conditionalOnOrSelf {j | c j = k}).expect y
    (μ.expect (fun j ↦ p j * y j) / r -
      μ.expect (fun j ↦ (1 - p j) * y j) / (1 - r)) -
      ((μ.map c).expect (fun k ↦ P k * Y k) / r -
        (μ.map c).expect (fun k ↦ (1 - P k) * Y k) / (1 - r)) =
      μ.expect (fun j ↦ (p j - P (c j)) * (y j - Y (c j))) / (r * (1 - r)) := by
  intro r P Y
  have he : (μ.map c).expect Y = μ.expect y := μ.expect_fiberMean c y
  rw [← μ.expect_mul_sub_fiberMean c p y]
  simp only [sub_mul, one_mul, expect_sub, he]
  have hr' : 0 < r := hr
  have hu' : 0 < 1 - r := sub_pos.mpr hu
  field_simp
  ring

/-- The cross-moment error is bounded in square by the product of the two second-moment
losses. Both are computed by comparing fine and pooled moments. -/
theorem expect_mul_sub_fiberMean_sq_le :
    let P := fun k ↦ (μ.conditionalOnOrSelf {j | c j = k}).expect p
    let Y := fun k ↦ (μ.conditionalOnOrSelf {j | c j = k}).expect y
    (μ.expect (fun j ↦ p j * y j) - (μ.map c).expect (fun k ↦ P k * Y k)) ^ 2 ≤
      (μ.expect (fun j ↦ p j ^ 2) - (μ.map c).expect (fun k ↦ P k ^ 2)) *
        (μ.expect (fun j ↦ y j ^ 2) - (μ.map c).expect (fun k ↦ Y k ^ 2)) := by
  intro P Y
  rw [μ.expect_mul_sub_fiberMean c p y, μ.expect_sq_sub_fiberMean c p,
    μ.expect_sq_sub_fiberMean c y]
  exact μ.expect_mul_sq_le (fun j ↦ p j - P (c j)) (fun j ↦ y j - Y (c j))

/-- Equality holds if the first residual vanishes on the support or the second is one
common multiple of the first on the support. A zero second residual uses slope zero. -/
theorem expect_mul_sub_fiberMean_sq_eq_iff :
    let P := fun k ↦ (μ.conditionalOnOrSelf {j | c j = k}).expect p
    let Y := fun k ↦ (μ.conditionalOnOrSelf {j | c j = k}).expect y
    (μ.expect (fun j ↦ p j * y j) - (μ.map c).expect (fun k ↦ P k * Y k)) ^ 2 =
      (μ.expect (fun j ↦ p j ^ 2) - (μ.map c).expect (fun k ↦ P k ^ 2)) *
        (μ.expect (fun j ↦ y j ^ 2) - (μ.map c).expect (fun k ↦ Y k ^ 2)) ↔
      (∀ j, 0 < μ.pmf j → p j = P (c j)) ∨
        ∃ t : ℝ, ∀ j, 0 < μ.pmf j → y j - Y (c j) = t * (p j - P (c j)) := by
  intro P Y
  rw [μ.expect_mul_sub_fiberMean c p y, μ.expect_sq_sub_fiberMean c p,
    μ.expect_sq_sub_fiberMean c y]
  simpa only [sub_eq_zero] using μ.expect_mul_sq_eq_iff
    (fun j ↦ p j - P (c j)) (fun j ↦ y j - Y (c j))

/-- The squared error in the group mean gap is controlled by both second-moment losses.
No sign restriction on the residual cross moment is needed. -/
theorem groupMeanGap_sub_fiberMean_sq_le (hr : 0 < μ.expect p) (hu : μ.expect p < 1) :
    let r := μ.expect p
    let P := fun k ↦ (μ.conditionalOnOrSelf {j | c j = k}).expect p
    let Y := fun k ↦ (μ.conditionalOnOrSelf {j | c j = k}).expect y
    ((μ.expect (fun j ↦ p j * y j) / r -
      μ.expect (fun j ↦ (1 - p j) * y j) / (1 - r)) -
      ((μ.map c).expect (fun k ↦ P k * Y k) / r -
        (μ.map c).expect (fun k ↦ (1 - P k) * Y k) / (1 - r))) ^ 2 ≤
      ((μ.expect (fun j ↦ p j ^ 2) - (μ.map c).expect (fun k ↦ P k ^ 2)) *
        (μ.expect (fun j ↦ y j ^ 2) - (μ.map c).expect (fun k ↦ Y k ^ 2))) /
        (r * (1 - r)) ^ 2 := by
  intro r P Y
  rw [μ.groupMeanGap_sub_fiberMean c p y hr hu, div_pow, ← μ.expect_mul_sub_fiberMean c p y]
  exact div_le_div_of_nonneg_right (μ.expect_mul_sub_fiberMean_sq_le c p y) (sq_nonneg _)

/-- The normalized bound is exact under the same support condition as the unscaled bound. -/
theorem groupMeanGap_sub_fiberMean_sq_eq_iff (hr : 0 < μ.expect p) (hu : μ.expect p < 1) :
    let r := μ.expect p
    let P := fun k ↦ (μ.conditionalOnOrSelf {j | c j = k}).expect p
    let Y := fun k ↦ (μ.conditionalOnOrSelf {j | c j = k}).expect y
    ((μ.expect (fun j ↦ p j * y j) / r -
      μ.expect (fun j ↦ (1 - p j) * y j) / (1 - r)) -
      ((μ.map c).expect (fun k ↦ P k * Y k) / r -
        (μ.map c).expect (fun k ↦ (1 - P k) * Y k) / (1 - r))) ^ 2 =
      ((μ.expect (fun j ↦ p j ^ 2) - (μ.map c).expect (fun k ↦ P k ^ 2)) *
        (μ.expect (fun j ↦ y j ^ 2) - (μ.map c).expect (fun k ↦ Y k ^ 2))) /
        (r * (1 - r)) ^ 2 ↔
      (∀ j, 0 < μ.pmf j → p j = P (c j)) ∨
        ∃ t : ℝ, ∀ j, 0 < μ.pmf j → y j - Y (c j) = t * (p j - P (c j)) := by
  intro r P Y
  rw [μ.groupMeanGap_sub_fiberMean c p y hr hu, div_pow, ← μ.expect_mul_sub_fiberMean c p y]
  rw [div_left_inj₀ (pow_ne_zero 2 (mul_pos hr (sub_pos.mpr hu)).ne')]
  exact μ.expect_mul_sub_fiberMean_sq_eq_iff c p y

end MathEconLib.Probability.FinDist
