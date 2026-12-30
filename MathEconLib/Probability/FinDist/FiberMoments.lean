/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
-/
module

public import MathEconLib.Probability.FinDist.ConditionalExpect
public import MathEconLib.Probability.FinDist.Map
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
  have hm (k : K) : (μ.map c).pmf k = μ.probEvent {j | c j = k} := by
    rw [pmf_eq_coe, map_apply, probEvent_eq_sum_filter]
    rfl
  have he (k : K) :
      μ.probEvent {j | c j = k} * (μ.conditionalOnOrSelf {j | c j = k}).expect p =
        μ.expect (fun j ↦ if c j = k then p j else 0) :=
    μ.probEvent_smul_expect_conditionalOnOrSelf {j | c j = k} p
  rw [expect_eq_sum (μ.map c)]
  simp only [hm, smul_eq_mul, ← mul_assoc, he]
  simp only [expect_eq_sum, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset K))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single (c j)]
  · simp [mul_assoc]
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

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
  have hp : μ.expect (fun j ↦ p j * Y (c j)) = (μ.map c).expect (fun k ↦ P k * Y k) :=
    μ.expect_mul_fiberMean c p Y
  have hy : μ.expect (fun j ↦ P (c j) * y j) = (μ.map c).expect (fun k ↦ P k * Y k) := by
    simpa only [P, Y, mul_comm] using μ.expect_mul_fiberMean c y P
  have h := μ.expect_map c (fun k ↦ P k * Y k)
  simp only [Function.comp_def] at h
  simp only [sub_mul, mul_sub, expect_sub, hp, hy, ← h]
  ring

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
  rw [eq_comm, ← sub_eq_zero, μ.expect_sq_sub_fiberMean c p, expect_eq_sum]
  simp only [smul_eq_mul]
  rw [Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ ↦ mul_nonneg (μ.nonneg j) (sq_nonneg (p j - P (c j))))]
  constructor
  · intro h i j hi hj hc
    have he (k : J) (hk : 0 < μ.pmf k) : p k = P (c k) :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp (h k (Finset.mem_univ _))).resolve_left
        hk.ne'))
    exact (he i hi).trans ((congrArg P hc).trans (he j hj).symm)
  · intro h j _
    rcases (μ.nonneg j).eq_or_lt with hj | hj
    · rw [← hj, zero_mul]
    suffices p j = P (c j) by
      change μ.pmf j * (p j - P (c j)) ^ 2 = 0
      rw [this, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero]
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

end MathEconLib.Probability.FinDist
