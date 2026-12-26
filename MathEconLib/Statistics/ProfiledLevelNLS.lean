/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nonlinear least squares in levels with a free scale

Let `y` be observations on a finite index set, possibly including zeros. The model
predicts `a * m θ i` at observation `i`, where a single positive scale `a` multiplies a
vector of predictions `m θ`. The application can solve an equilibrium to produce this
vector. The shape parameter `θ` need not be scalar.

* `levelRSS_profile_identity` separates the loss at the optimal scale from the
  squared error due to any other choice of scale.
* `unique_profile_iff_unique_alignment` reduces uniqueness to maximizing the inner
  product of the observations with the unit-length prediction vector.
* `levelEstimator_eq_iff_of_strict_profile` identifies the unique minimizing pair
  from a strict comparison of the profiles.

A zero prediction vector makes the loss constant in the scale. For a nonzero
vector, the closed-form scale is positive exactly when the data-shape dot product
is positive. If that dot product is nonpositive, halving any positive scale
strictly improves the loss, so no positive scale attains its minimum. Positive
predictions and nonnegative data with at least one positive observation ensure
a positive dot product. Proportional
predictions at different parameters tie after profiling. Neither equilibrium uniqueness
at fixed parameters nor a stationary point alone gives estimation uniqueness.

The worked example `MathEconLibExamples.Econometrics.GravityLevelNLS` compares the
fits obtained by keeping and by omitting an observed zero.
-/

@[expose] public section
noncomputable section
namespace MathEconLib.Statistics.ProfiledLevelNLS

variable {I Θ : Type*} [Fintype I]

/-- Sum of squared observations. -/
def levelDataNormSq (y : I → ℝ) : ℝ := ∑ i, y i ^ 2

/-- Sum of squared predictions before scaling. -/
def levelShapeNormSq (m : Θ → I → ℝ) (θ : Θ) : ℝ := ∑ i, m θ i ^ 2

/-- Inner product of the observations and the unscaled prediction vector. -/
def levelDataShapeDot (y : I → ℝ) (m : Θ → I → ℝ) (θ : Θ) : ℝ :=
  ∑ i, y i * m θ i

/-- Closed-form least-squares scale. Its positive-scale interpretation requires a
nonzero shape and a positive data-shape dot product. -/
def levelOptimalScale (y : I → ℝ) (m : Θ → I → ℝ) (θ : Θ) : ℝ :=
  levelDataShapeDot y m θ / levelShapeNormSq m θ

/-- Residual sum of squares for a pair of shape and scale parameters. -/
def levelRSS (y : I → ℝ) (m : Θ → I → ℝ) (p : Θ × ℝ) : ℝ :=
  ∑ i, (y i - p.2 * m p.1 i) ^ 2

/-- Unconstrained scale profile at a nonzero shape. It is attained at a positive
scale when the dot product is positive; otherwise it is only a lower bound for positive scales. -/
def profiledLevelRSS (y : I → ℝ) (m : Θ → I → ℝ) (θ : Θ) : ℝ :=
  levelDataNormSq y - levelDataShapeDot y m θ ^ 2 / levelShapeNormSq m θ

/-- The squared shape norm is positive exactly when the prediction vector is nonzero. -/
theorem levelShapeNormSq_pos_iff (m : Θ → I → ℝ) (θ : Θ) :
    0 < levelShapeNormSq m θ ↔ ∃ i, m θ i ≠ 0 := by
  simp [levelShapeNormSq, Finset.sum_pos_iff_of_nonneg (fun i _ => sq_nonneg (m θ i)),
    sq_pos_iff]

/-- Expansion of the actual finite-sample loss. -/
theorem levelRSS_expand (y : I → ℝ) (m : Θ → I → ℝ) (p : Θ × ℝ) :
    levelRSS y m p = levelDataNormSq y - 2 * p.2 * levelDataShapeDot y m p.1 +
      p.2 ^ 2 * levelShapeNormSq m p.1 := by
  simp only [levelRSS, levelDataNormSq, levelDataShapeDot, levelShapeNormSq,
    Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- A zero prediction vector leaves the loss constant at every scale. -/
theorem levelRSS_of_shape_zero (y : I → ℝ) (m : Θ → I → ℝ) (θ : Θ)
    (hm : ∀ i, m θ i = 0) (a : ℝ) :
    levelRSS y m (θ, a) = levelDataNormSq y := by
  simp [levelRSS, levelDataNormSq, hm]

/-- For a nonzero shape with a nonpositive dot product, every positive scale
can be improved by halving it. -/
theorem levelRSS_halve_lt_of_dot_nonpos (y : I → ℝ) (m : Θ → I → ℝ) (θ : Θ)
    (hn : 0 < levelShapeNormSq m θ) (hd : levelDataShapeDot y m θ ≤ 0)
    (a : ℝ) (ha : 0 < a) :
    levelRSS y m (θ, a / 2) < levelRSS y m (θ, a) := by
  rw [levelRSS_expand, levelRSS_expand]
  have hquad := mul_pos (sq_pos_of_pos ha) hn
  have hlin := mul_nonpos_of_nonneg_of_nonpos ha.le hd
  dsimp only
  nlinarith

/-- No positive scale minimizes the loss at a nonzero shape with nonpositive dot product. -/
theorem not_exists_positive_scale_minimizer_of_dot_nonpos
    (y : I → ℝ) (m : Θ → I → ℝ) (θ : Θ)
    (hn : 0 < levelShapeNormSq m θ) (hd : levelDataShapeDot y m θ ≤ 0) :
    ¬ ∃ a : ℝ, 0 < a ∧ ∀ b : ℝ, 0 < b → levelRSS y m (θ, a) ≤ levelRSS y m (θ, b) := by
  rintro ⟨a, ha, hmin⟩
  exact (not_lt_of_ge (hmin (a / 2) (half_pos ha)))
    (levelRSS_halve_lt_of_dot_nonpos y m θ hn hd a ha)

/-- Completion of the square eliminates the free multiplicative scale exactly. -/
theorem levelRSS_profile_identity (y : I → ℝ) (m : Θ → I → ℝ) (p : Θ × ℝ)
    (hn : levelShapeNormSq m p.1 ≠ 0) :
    levelRSS y m p = profiledLevelRSS y m p.1 +
      levelShapeNormSq m p.1 * (p.2 - levelOptimalScale y m p.1) ^ 2 := by
  rw [levelRSS_expand]
  unfold profiledLevelRSS levelOptimalScale
  field_simp
  ring

/-- The scale chosen by the normal equation is feasible. -/
theorem levelOptimalScale_pos (y : I → ℝ) (m : Θ → I → ℝ) (θ : Θ)
    (hd : 0 < levelDataShapeDot y m θ) (hn : 0 < levelShapeNormSq m θ) :
    0 < levelOptimalScale y m θ := div_pos hd hn

/-- At a nonzero shape, the closed-form scale is positive exactly when the dot product is. -/
theorem levelOptimalScale_pos_iff (y : I → ℝ) (m : Θ → I → ℝ) (θ : Θ)
    (hn : 0 < levelShapeNormSq m θ) :
    0 < levelOptimalScale y m θ ↔ 0 < levelDataShapeDot y m θ := by
  exact div_pos_iff_of_pos_right hn

/-- Evaluating at the least-squares scale yields the profiled criterion. -/
theorem levelRSS_at_optimalScale (y : I → ℝ) (m : Θ → I → ℝ) (θ : Θ)
    (hn : levelShapeNormSq m θ ≠ 0) :
    levelRSS y m (θ, levelOptimalScale y m θ) = profiledLevelRSS y m θ := by
  rw [levelRSS_profile_identity y m _ hn]
  simp

/-- Equality with the profiled loss identifies the scale uniquely. -/
theorem levelRSS_eq_profile_iff (y : I → ℝ) (m : Θ → I → ℝ)
    (θ : Θ) (a : ℝ) (hn : 0 < levelShapeNormSq m θ) :
    levelRSS y m (θ, a) = profiledLevelRSS y m θ ↔
      a = levelOptimalScale y m θ := by
  rw [levelRSS_profile_identity y m _ (ne_of_gt hn)]
  constructor
  · intro h
    have hs := sq_nonneg (a - levelOptimalScale y m θ)
    have hz : (a - levelOptimalScale y m θ) ^ 2 = 0 := by nlinarith
    nlinarith
  · intro h
    simp [h]

/-- Nonnegative observations, with at least one positive observation, and
strictly positive fitted shapes give a positive data-shape inner product.
In particular this permits zero-flow cells in the sample. -/
theorem levelDataShapeDot_pos_of_nonneg
    (y : I → ℝ) (m : Θ → I → ℝ) (θ : Θ)
    (hy : ∀ i, 0 ≤ y i) (hm : ∀ i, 0 < m θ i)
    (hobs : ∃ i, 0 < y i) : 0 < levelDataShapeDot y m θ := by
  obtain ⟨i, hi⟩ := hobs
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hy j) (hm j).le)
    ⟨i, Finset.mem_univ i, mul_pos hi (hm i)⟩

/-- A positive fitted shape on a nonempty sample has positive squared norm. -/
theorem levelShapeNormSq_pos [Nonempty I]
    (m : Θ → I → ℝ) (θ : Θ) (hm : ∀ i, 0 < m θ i) :
    0 < levelShapeNormSq m θ := by
  exact Finset.sum_pos (fun i _ => sq_pos_of_pos (hm i)) Finset.univ_nonempty

/-- A unique profiled minimizer lifts to a unique pair over strictly positive
scales. The coefficient of the scale gap may vary with the slope. -/
theorem existsUnique_levelEstimator_of_profile
    (y : I → ℝ) (m : Θ → I → ℝ)
    (hn : ∀ θ, 0 < levelShapeNormSq m θ)
    (hd : ∀ θ, 0 < levelDataShapeDot y m θ)
    (hu : ∃! θ, ∀ η, profiledLevelRSS y m θ ≤ profiledLevelRSS y m η) :
    ∃! p : Θ × ℝ, 0 < p.2 ∧
      ∀ q : Θ × ℝ, 0 < q.2 → levelRSS y m p ≤ levelRSS y m q := by
  obtain ⟨θ, hmin, huniq⟩ := hu
  have heval := levelRSS_at_optimalScale y m
  have hbound : ∀ p : Θ × ℝ, profiledLevelRSS y m p.1 ≤ levelRSS y m p := by
    intro p
    rw [levelRSS_profile_identity y m p (ne_of_gt (hn p.1))]
    exact le_add_of_nonneg_right (mul_nonneg (hn p.1).le (sq_nonneg _))
  refine ⟨(θ, levelOptimalScale y m θ), ⟨levelOptimalScale_pos y m θ (hd θ) (hn θ), ?_⟩, ?_⟩
  · intro q _
    rw [heval θ (ne_of_gt (hn θ))]
    exact (hmin q.1).trans (hbound q)
  · intro p hp
    have hθ : p.1 = θ := by
      apply huniq
      intro η
      have hh := hp.2 (η, levelOptimalScale y m η)
        (levelOptimalScale_pos y m η (hd η) (hn η))
      rw [heval η (ne_of_gt (hn η))] at hh
      exact (hbound p).trans hh
    have hh := hp.2 (θ, levelOptimalScale y m θ)
      (levelOptimalScale_pos y m θ (hd θ) (hn θ))
    rw [levelRSS_profile_identity y m p (ne_of_gt (hn p.1)),
      heval θ (ne_of_gt (hn θ)), hθ] at hh
    have hs : p.2 = levelOptimalScale y m θ := by
      have hpos := hn θ
      have hsq := sq_nonneg (p.2 - levelOptimalScale y m θ)
      have hz : (p.2 - levelOptimalScale y m θ) ^ 2 = 0 := by nlinarith
      nlinarith [sq_nonneg (p.2 - levelOptimalScale y m θ)]
    exact Prod.ext hθ hs

/-- Strict comparison of the profiles identifies the minimizing shape and scale.
Only the proposed minimizer needs a positive data-shape dot product. -/
theorem levelEstimator_eq_iff_of_strict_profile
    (y : I → ℝ) (m : Θ → I → ℝ) (θ : Θ)
    (hn : ∀ η, 0 < levelShapeNormSq m η)
    (hd : 0 < levelDataShapeDot y m θ)
    (hstrict : ∀ η, η ≠ θ → profiledLevelRSS y m θ < profiledLevelRSS y m η)
    (p : Θ × ℝ) :
    (0 < p.2 ∧ ∀ q : Θ × ℝ, 0 < q.2 → levelRSS y m p ≤ levelRSS y m q) ↔
      p = (θ, levelOptimalScale y m θ) := by
  have ha := levelOptimalScale_pos y m θ hd (hn θ)
  have heval := levelRSS_at_optimalScale y m θ (ne_of_gt (hn θ))
  have hbound : ∀ q : Θ × ℝ, profiledLevelRSS y m q.1 ≤ levelRSS y m q := by
    intro q
    rw [levelRSS_profile_identity y m q (ne_of_gt (hn q.1))]
    exact le_add_of_nonneg_right (mul_nonneg (hn q.1).le (sq_nonneg _))
  constructor
  · intro hp
    have hle := hp.2 (θ, levelOptimalScale y m θ) ha
    rw [heval] at hle
    have hθ : p.1 = θ := by
      by_contra hne
      exact (not_lt_of_ge ((hbound p).trans hle)) (hstrict p.1 hne)
    have heq : levelRSS y m p = profiledLevelRSS y m p.1 :=
      le_antisymm (by simpa only [hθ] using hle) (hbound p)
    have hs := (levelRSS_eq_profile_iff y m p.1 p.2 (hn p.1)).mp heq
    exact Prod.ext hθ (by simpa only [hθ] using hs)
  · rintro rfl
    refine ⟨ha, ?_⟩
    intro q _
    rw [heval]
    by_cases hθ : q.1 = θ
    · exact hθ ▸ hbound q
    · exact (hstrict q.1 hθ).le.trans (hbound q)

/-- Strict global comparison gives a unique pair over positive scales. -/
theorem existsUnique_levelEstimator_of_strict_profile
    (y : I → ℝ) (m : Θ → I → ℝ) (θ : Θ)
    (hn : ∀ η, 0 < levelShapeNormSq m η)
    (hd : ∀ η, 0 < levelDataShapeDot y m η)
    (hstrict : ∀ η, η ≠ θ → profiledLevelRSS y m θ < profiledLevelRSS y m η) :
    ∃! p : Θ × ℝ, 0 < p.2 ∧
      ∀ q : Θ × ℝ, 0 < q.2 → levelRSS y m p ≤ levelRSS y m q := by
  simp only [levelEstimator_eq_iff_of_strict_profile y m θ hn (hd θ) hstrict]
  exact existsUnique_eq

/-- Uncentered alignment with the fitted shape, normalized by its length. -/
def levelNormalizedAlignment (y : I → ℝ) (m : Θ → I → ℝ) (θ : Θ) : ℝ :=
  levelDataShapeDot y m θ / Real.sqrt (levelShapeNormSq m θ)

/-- The reduction in squared error is the squared normalized inner product. -/
theorem profiledLevelRSS_alignment (y : I → ℝ) (m : Θ → I → ℝ) (θ : Θ)
    (hn : 0 < levelShapeNormSq m θ) :
    profiledLevelRSS y m θ = levelDataNormSq y - levelNormalizedAlignment y m θ ^ 2 := by
  simp only [profiledLevelRSS, levelNormalizedAlignment, div_pow, Real.sq_sqrt hn.le]

/-- With positive inner products, minimizing the profile exactly reverses the
ordering of normalized alignment. -/
theorem profiledLevelRSS_le_iff_alignment_ge
    (y : I → ℝ) (m : Θ → I → ℝ) (θ η : Θ)
    (hnθ : 0 < levelShapeNormSq m θ) (hnη : 0 < levelShapeNormSq m η)
    (hdθ : 0 < levelDataShapeDot y m θ) (hdη : 0 < levelDataShapeDot y m η) :
    profiledLevelRSS y m θ ≤ profiledLevelRSS y m η ↔
      levelNormalizedAlignment y m η ≤ levelNormalizedAlignment y m θ := by
  have ha : 0 < levelNormalizedAlignment y m θ := div_pos hdθ (Real.sqrt_pos.2 hnθ)
  have hb : 0 < levelNormalizedAlignment y m η := div_pos hdη (Real.sqrt_pos.2 hnη)
  rw [profiledLevelRSS_alignment y m θ hnθ, profiledLevelRSS_alignment y m η hnη]
  constructor <;> intro h <;> nlinarith

/-- Unique profiled minimization and unique normalized-alignment maximization
are equivalent, including the identity of the optimizer. -/
theorem unique_profile_iff_unique_alignment
    (y : I → ℝ) (m : Θ → I → ℝ)
    (hn : ∀ θ, 0 < levelShapeNormSq m θ)
    (hd : ∀ θ, 0 < levelDataShapeDot y m θ) :
    (∃! θ, ∀ η, profiledLevelRSS y m θ ≤ profiledLevelRSS y m η) ↔
      ∃! θ, ∀ η, levelNormalizedAlignment y m η ≤ levelNormalizedAlignment y m θ := by
  simp only [profiledLevelRSS_le_iff_alignment_ge y m _ _ (hn _) (hn _) (hd _) (hd _)]

/-- Positive proportionality is invisible after eliminating the free scale. -/
theorem profiledLevelRSS_eq_of_proportional
    (y : I → ℝ) (m : Θ → I → ℝ) (θ η : Θ) (k : ℝ)
    (hk : 0 < k) (hn : 0 < levelShapeNormSq m θ)
    (hprop : ∀ i, m η i = k * m θ i) :
    profiledLevelRSS y m η = profiledLevelRSS y m θ := by
  have hd : levelDataShapeDot y m η = k * levelDataShapeDot y m θ := by
    simp only [levelDataShapeDot, hprop, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hm : levelShapeNormSq m η = k ^ 2 * levelShapeNormSq m θ := by
    simp only [levelShapeNormSq, hprop, mul_pow, Finset.mul_sum]
  unfold profiledLevelRSS
  rw [hd, hm]
  field_simp

/-- If two distinct slopes generate positively proportional shapes, neither
can be the uniquely minimizing profiled slope. -/
theorem not_unique_profile_at_proportional
    (y : I → ℝ) (m : Θ → I → ℝ) (θ η : Θ) (k : ℝ)
    (hk : 0 < k) (hn : 0 < levelShapeNormSq m θ)
    (hprop : ∀ i, m η i = k * m θ i) (hne : η ≠ θ) :
    ¬ ((∀ z, profiledLevelRSS y m θ ≤ profiledLevelRSS y m z) ∧
      (∀ z, (∀ w, profiledLevelRSS y m z ≤ profiledLevelRSS y m w) → z = θ)) := by
  intro h
  apply hne
  apply h.2 η
  intro w
  rw [profiledLevelRSS_eq_of_proportional y m θ η k hk hn hprop]
  exact h.1 w

end MathEconLib.Statistics.ProfiledLevelNLS
