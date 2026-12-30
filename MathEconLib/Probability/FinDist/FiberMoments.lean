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

private noncomputable def cross : ℝ := μ.expect fun j ↦ p j * y j

/-- Weighted second moment. -/
private noncomputable def energy : ℝ := μ.expect fun j ↦ (p j) ^ 2

private theorem energy_nonneg : 0 ≤ energy μ p :=
  μ.expect_nonneg _ fun _ ↦ sq_nonneg _

private theorem energy_zero_iff :
    energy μ p = 0 ↔ ∀ j, 0 < μ.pmf j → p j = 0 := by
  unfold energy
  rw [FinDist.expect_eq_sum]
  simp only [smul_eq_mul]
  rw [Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ ↦ mul_nonneg (μ.nonneg j) (sq_nonneg (p j)))]
  constructor
  · intro h j hj
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (h j (Finset.mem_univ _))).resolve_left hj.ne')
  · intro h j _
    rcases (μ.nonneg j).eq_or_lt with h0 | hp
    · rw [← h0, zero_mul]
    · rw [h j hp, zero_pow (by decide : 2 ≠ 0), mul_zero]

private theorem cross_zero_left (h : energy μ p = 0) : cross μ p y = 0 := by
  rw [cross, FinDist.expect_eq_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rcases (μ.nonneg j).eq_or_lt with hj | hj
  · simp only [← hj, zero_smul]
  · simp [(energy_zero_iff μ p).mp h j hj]

private theorem complete_square (t : ℝ) :
    energy μ p * energy μ (fun j ↦ y j - t * p j) =
      energy μ p * energy μ y - (cross μ p y) ^ 2 + (t * energy μ p - cross μ p y) ^ 2 := by
  have h : energy μ (fun j ↦ y j - t * p j) =
      energy μ y - (2 * t) * cross μ p y + t ^ 2 * energy μ p := by
    simp only [energy, cross, FinDist.expect_eq_sum, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h]
  ring

private theorem complete_square_min (h : energy μ p ≠ 0) :
    energy μ p * energy μ (fun j ↦ y j - cross μ p y / energy μ p * p j) =
      energy μ p * energy μ y - (cross μ p y) ^ 2 := by
  rw [complete_square, div_mul_cancel₀ _ h, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero]

private theorem cross_bound : (cross μ p y) ^ 2 ≤ energy μ p * energy μ y := by
  by_cases h : energy μ p = 0
  · rw [cross_zero_left μ p y h, h]
    simp
  · rw [← sub_nonneg, ← complete_square_min μ p y h]
    exact mul_nonneg (energy_nonneg _ _) (energy_nonneg _ _)

/-- Equality in the weighted Cauchy bound includes the zero first vector. Otherwise
the same slope must work at all positive-mass occupations, not one slope per cell. -/
private theorem cross_bound_eq_iff :
    (cross μ p y) ^ 2 = energy μ p * energy μ y ↔
      (∀ j, 0 < μ.pmf j → p j = 0) ∨
      ∃ t : ℝ, ∀ j, 0 < μ.pmf j → y j = t * p j := by
  rw [← energy_zero_iff]
  constructor
  · intro h
    by_cases h0 : energy μ p = 0
    · exact Or.inl h0
    · right
      refine ⟨cross μ p y / energy μ p, ?_⟩
      have eq := complete_square_min μ p y h0
      rw [← h, sub_self] at eq
      have hz := (mul_eq_zero.mp eq).resolve_left h0
      exact fun j hj ↦ sub_eq_zero.mp ((energy_zero_iff μ _).mp hz j hj)
  · rintro (h | ⟨t, ht⟩)
    · rw [cross_zero_left μ p y h, h]
      simp
    · have hz : energy μ (fun j ↦ y j - t * p j) = 0 :=
        (energy_zero_iff μ _).mpr fun j hj ↦ sub_eq_zero.mpr (ht j hj)
      have eq := complete_square μ p y t
      rw [hz, mul_zero] at eq
      apply le_antisymm (cross_bound μ p y)
      linarith only [eq, sq_nonneg (t * energy μ p - cross μ p y)]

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
  exact cross_bound μ (fun j ↦ p j - P (c j)) (fun j ↦ y j - Y (c j))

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
  simpa only [cross, energy, sub_eq_zero] using cross_bound_eq_iff μ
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
