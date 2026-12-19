/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.Compact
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
* `levelRSS_gt_of_support` rules out a shape at all positive scales by a linear inequality.
* `existsUnique_levelEstimator_compact_cover` uses strict convexity on a compact
  region and lower bounds elsewhere. Each application must establish those bounds.

The positive dot-product assumption holds for positive predictions and nonnegative
data with at least one positive observation. It excludes the all-zero sample, for which
a positive scale can approach zero without attaining the infimum. Proportional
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

/-- Least-squares scale at a given shape, positive when the norm and dot product are positive. -/
def levelOptimalScale (y : I → ℝ) (m : Θ → I → ℝ) (θ : Θ) : ℝ :=
  levelDataShapeDot y m θ / levelShapeNormSq m θ

/-- Residual sum of squares for a pair of shape and scale parameters. -/
def levelRSS (y : I → ℝ) (m : Θ → I → ℝ) (p : Θ × ℝ) : ℝ :=
  ∑ i, (y i - p.2 * m p.1 i) ^ 2

/-- Loss after minimizing over scale when the shape norm and dot product are positive. -/
def profiledLevelRSS (y : I → ℝ) (m : Θ → I → ℝ) (θ : Θ) : ℝ :=
  levelDataNormSq y - levelDataShapeDot y m θ ^ 2 / levelShapeNormSq m θ

/-- Expansion of the actual finite-sample loss. -/
theorem levelRSS_expand (y : I → ℝ) (m : Θ → I → ℝ) (p : Θ × ℝ) :
    levelRSS y m p = levelDataNormSq y - 2 * p.2 * levelDataShapeDot y m p.1 +
      p.2 ^ 2 * levelShapeNormSq m p.1 := by
  simp only [levelRSS, levelDataNormSq, levelDataShapeDot, levelShapeNormSq,
    Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Exact supporting-vector decomposition, valid for any vector `v`. -/
theorem levelRSS_support_identity (y v : I → ℝ) (m : Θ → I → ℝ)
    (θ : Θ) (a : ℝ) :
    levelRSS y m (θ, a) = levelDataNormSq y - levelDataNormSq v +
      2 * a * (∑ i, (v i - y i) * m θ i) +
      ∑ i, (v i - a * m θ i) ^ 2 := by
  simp only [levelRSS, levelDataNormSq, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- A supporting vector excludes every strictly positive scale at a shape,
without division or optimization over that scale. -/
theorem levelRSS_gt_of_support (y v : I → ℝ) (m : Θ → I → ℝ)
    (θ : Θ) (a cutoff : ℝ) (ha : 0 < a)
    (hcut : cutoff ≤ levelDataNormSq y - levelDataNormSq v)
    (hsep : 0 < ∑ i, (v i - y i) * m θ i) :
    cutoff < levelRSS y m (θ, a) := by
  rw [levelRSS_support_identity y v m θ a]
  have hsq : 0 ≤ ∑ i, (v i - a * m θ i) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hp := mul_pos ha hsep
  nlinarith

/-- The affine tangent lower bound in residual space, for arbitrary `e`. -/
theorem levelRSS_tangent_lower (y e : I → ℝ) (m : Θ → I → ℝ)
    (θ : Θ) (a : ℝ) :
    2 * (∑ i, e i * (y i - a * m θ i)) - levelDataNormSq e ≤
      levelRSS y m (θ, a) := by
  simp only [levelDataNormSq, levelRSS, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  nlinarith [sq_nonneg ((y i - a * m θ i) - e i)]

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

/-- Division-free exact test for a strict exterior lower threshold. Positivity
of the dot product is needed for a positive minimizing scale, not this identity. -/
theorem profiledLevelRSS_gt_iff (y : I → ℝ) (m : Θ → I → ℝ) (θ : Θ) (c : ℝ)
    (hn : 0 < levelShapeNormSq m θ) :
    c < profiledLevelRSS y m θ ↔
      levelDataShapeDot y m θ ^ 2 < (levelDataNormSq y - c) * levelShapeNormSq m θ := by
  unfold profiledLevelRSS
  rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt']
  exact div_lt_iff₀ hn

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

/-- Strict global comparison is a sufficient slope-identification certificate. -/
theorem existsUnique_levelEstimator_of_strict_profile
    (y : I → ℝ) (m : Θ → I → ℝ) (θ : Θ)
    (hn : ∀ η, 0 < levelShapeNormSq m η)
    (hd : ∀ η, 0 < levelDataShapeDot y m η)
    (hstrict : ∀ η, η ≠ θ → profiledLevelRSS y m θ < profiledLevelRSS y m η) :
    ∃! p : Θ × ℝ, 0 < p.2 ∧
      ∀ q : Θ × ℝ, 0 < q.2 → levelRSS y m p ≤ levelRSS y m q := by
  apply existsUnique_levelEstimator_of_profile y m hn hd
  refine ⟨θ, ?_, ?_⟩
  · intro η
    by_cases h : η = θ
    · simp [h]
    · exact (hstrict η h).le
  · intro η hη
    by_contra h
    exact (not_lt_of_ge (hη θ)) (hstrict η h)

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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Compact central-region certificate. No existence or stationarity assumption
is made. The cover need only cover the complement of `K`. -/
private theorem existsUnique_globalMin_of_compact_cover {J : Type*}
    (f : E → ℝ) (K : Set E) (c : E) (cover : J → Set E) (lower : J → ℝ)
    (hK : IsCompact K) (hc : c ∈ K) (hf : ContinuousOn f K)
    (hstrict : StrictConvexOn ℝ K f)
    (hcover : ∀ x, x ∉ K → ∃ j, x ∈ cover j)
    (hlower : ∀ j x, x ∈ cover j → lower j ≤ f x)
    (hgap : ∀ j, f c < lower j) :
    ∃! x, ∀ y, f x ≤ f y := by
  obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn ⟨c, hc⟩ hf
  have hout : ∀ y, y ∉ K → f c < f y := by
    intro y hy
    obtain ⟨j, hj⟩ := hcover y hy
    exact (hgap j).trans_le (hlower j y hj)
  have hglobal : ∀ y, f x ≤ f y := by
    intro y
    by_cases hy : y ∈ K
    · exact hmin hy
    · exact (hmin hc).trans (hout y hy).le
  refine ⟨x, hglobal, ?_⟩
  intro y hy
  have hyK : y ∈ K := by
    by_contra hyK
    exact (not_lt_of_ge (hy c)) (hout y hyK)
  exact hstrict.eq_of_isMinOn (fun z _ => hy z) hmin hyK hx

/-- Conditional global certificate combining exact scale profiling with a
compact central region and an exhaustive strict exterior cover. -/
theorem existsUnique_levelEstimator_compact_cover {J : Type*}
    (y : I → ℝ) (m : E → I → ℝ) (K : Set E) (c : E)
    (cover : J → Set E) (lower : J → ℝ)
    (hn : ∀ θ, 0 < levelShapeNormSq m θ)
    (hd : ∀ θ, 0 < levelDataShapeDot y m θ)
    (hK : IsCompact K) (hc : c ∈ K)
    (hf : ContinuousOn (profiledLevelRSS y m) K)
    (hstrict : StrictConvexOn ℝ K (profiledLevelRSS y m))
    (hcover : ∀ x, x ∉ K → ∃ j, x ∈ cover j)
    (hlower : ∀ j x, x ∈ cover j → lower j ≤ profiledLevelRSS y m x)
    (hgap : ∀ j, profiledLevelRSS y m c < lower j) :
    ∃! p : E × ℝ, 0 < p.2 ∧
      ∀ q : E × ℝ, 0 < q.2 → levelRSS y m p ≤ levelRSS y m q := by
  apply existsUnique_levelEstimator_of_profile y m hn hd
  exact existsUnique_globalMin_of_compact_cover (profiledLevelRSS y m)
    K c cover lower hK hc hf hstrict hcover hlower hgap

end MathEconLib.Statistics.ProfiledLevelNLS
