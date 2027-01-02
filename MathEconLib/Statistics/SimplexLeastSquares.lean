/-
Copyright (c) 2027 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

public import MathEconLib.Optimization.SimplexQuadratic
public import MathEconLib.Statistics.ProfiledLeastSquares
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Least squares with weights on the simplex

Approximate a target `y` by a weighted average `∑ i, w i • x i` of predictors in a real inner
product space, where the weights are nonnegative and sum to one. The criterion is

`‖y - ∑ i, w i • x i‖² + ∑ i, w i * c i + ∑ i, r i * (w i)²`.

The linear cost `c` and the ridge coefficients `r` may be zero. Uses include

* synthetic control and synthetic difference in differences (Arkhangelsky et al. 2021,
  equations (2.1) and (2.3)), with a constant ridge for units and none for dates;
* distributional synthetic controls (Gunsilius 2023), with quantile functions as predictors;
* the penalized synthetic control of Abadie and L'Hour (2021), with `c i` proportional to the
  squared distance between `y` and `x i`.

Weights on observations enter by scaling each coordinate by the square root of its weight, and a
zero weight drops the coordinate. A penalty `‖∑ i, w i • z i‖²` with correlated terms, for example
on differences between adjacent weights, enters by extending each predictor by `z i` and the target
by zero (`loss_toLp_prod`). Free linear controls, such as an
intercept, are profiled out by residualizing the predictors and the target.

## Main definitions

* `SimplexLeastSquares.loss`, `SimplexLeastSquares.partialDeriv`: the criterion and its partial
  derivative in one weight.
* `SimplexLeastSquares.gap`: the weight-averaged partial derivative minus the smallest one.
* `SimplexLeastSquares.quadraticPart`, `SimplexLeastSquares.linearPart`: the criterion as a
  quadratic program over the weights.

## Main statements

* `SimplexLeastSquares.exists_forall_loss_le`: a fit exists.
* `SimplexLeastSquares.forall_loss_le_iff`, `SimplexLeastSquares.forall_loss_le_iff_exists`,
  `SimplexLeastSquares.forall_loss_le_iff_threshold`: optimality conditions. The first two allow
  zero ridge and impose no rank condition.
* `SimplexLeastSquares.loss_add_le`: an optimality gap computed from the partial derivatives bounds
  the excess loss and the distances between predictions and between weights.
* `SimplexLeastSquares.loss_le_add_gap`, `SimplexLeastSquares.sq_dist_le_gap`,
  `SimplexLeastSquares.forall_loss_le_iff_gap_eq_zero`: the gap bounds the excess loss and the
  distances from any fit, and it is zero exactly at a fit.
* `SimplexLeastSquares.sq_norm_expect_sub_le_gap`: the gap bounds the error in later predictions
  that are an affine function of the predictors.
* `SimplexLeastSquares.loss_eq`, `SimplexLeastSquares.partialDeriv_eq`,
  `SimplexLeastSquares.gap_eq`: the criterion, its partial derivatives, and its gap are those of
  the quadratic program.
* `SimplexLeastSquares.forall_loss_le_iff_of_forall_loss_le`: all fits, given one. They share the
  fitted value, the weights with a positive ridge, and the linear cost.
* `SimplexLeastSquares.eq_of_ridge_pos`, `SimplexLeastSquares.eq_of_affineIndependent`: the weights
  are unique under a positive ridge, or when the predictors are affinely independent.
* `SimplexLeastSquares.forall_profile_le_iff`, `SimplexLeastSquares.forall_profile_le_iff_exists`:
  profiling out free linear controls, and the optimality condition of the joint problem.

## References

* Dmitry Arkhangelsky, Susan Athey, David A. Hirshberg, Guido W. Imbens, and Stefan Wager (2021),
  *Synthetic Difference-in-Differences*, American Economic Review **111**(12), 4088–4118.
  [DOI: 10.1257/aer.20190159](https://doi.org/10.1257/aer.20190159).
* Florian F. Gunsilius (2023), *Distributional Synthetic Controls*, Econometrica **91**(3),
  1105–1117. [DOI: 10.3982/ECTA18260](https://doi.org/10.3982/ECTA18260).
* Alberto Abadie and Jérémy L'Hour (2021), *A Penalized Synthetic Control Estimator for
  Disaggregated Data*, Journal of the American Statistical Association **116**(536), 1817–1834.
  [DOI: 10.1080/01621459.2021.1971535](https://doi.org/10.1080/01621459.2021.1971535).
-/

@[expose] public section

open MathEconLib.Probability MathEconLib.Optimization
open scoped RealInnerProductSpace

namespace MathEconLib.Statistics.SimplexLeastSquares

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Squared prediction error, plus a linear cost and a ridge penalty on the weights. -/
noncomputable def loss (x : ι → E) (y : E) (c r : ι → ℝ) (w : FinDist ι) : ℝ :=
  ‖y - w.expect x‖ ^ 2 + w.expect c + ∑ i, r i * w.pmf i ^ 2

/-- The partial derivative of the criterion in the weight of `i`. -/
noncomputable def partialDeriv (x : ι → E) (y : E) (c r : ι → ℝ) (w : FinDist ι) (i : ι) : ℝ :=
  c i - 2 * ⟪y - w.expect x, x i⟫ + 2 * (r i * w.pmf i)

/-- The quadratic part of the criterion, as a quadratic form of the weights. -/
noncomputable def quadraticPart (x : ι → E) (r : ι → ℝ) : QuadraticMap ℝ (ι → ℝ) ℝ :=
  LinearMap.BilinMap.toQuadraticMap
    ((innerₗ E).compl₁₂ (Fintype.linearCombination ℝ x) (Fintype.linearCombination ℝ x)) +
  QuadraticMap.weightedSumSquares ℝ r

/-- The linear part of the criterion, apart from the constant `‖y‖²`. -/
noncomputable def linearPart (x : ι → E) (y : E) (c : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ :=
  Fintype.linearCombination ℝ c - (2 : ℝ) • (innerₗ E y).comp (Fintype.linearCombination ℝ x)

variable {x : ι → E} {y : E} {c r : ι → ℝ} {w v : FinDist ι}

/-- The quadratic part is the squared norm of the combined predictors plus the ridge penalty. -/
theorem quadraticPart_apply (f : ι → ℝ) :
    quadraticPart x r f = ‖∑ i, f i • x i‖ ^ 2 + ∑ i, r i * f i ^ 2 := by
  simp only [quadraticPart, add_apply, LinearMap.BilinMap.toQuadraticMap_apply,
    LinearMap.compl₁₂_apply, Fintype.linearCombination_apply, innerₗ_apply_apply,
    real_inner_self_eq_norm_sq, QuadraticMap.weightedSumSquares_apply, smul_eq_mul]
  simp only [sq]

/-- The criterion is a quadratic program over the weights, up to the constant `‖y‖²`. -/
theorem loss_eq (w : FinDist ι) :
    loss x y c r w = quadraticPart x r w.pmf + linearPart x y c w.pmf + ‖y‖ ^ 2 := by
  rw [quadraticPart_apply, loss, norm_sub_sq_real]
  simp only [linearPart, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    Fintype.linearCombination_apply, innerₗ_apply_apply, FinDist.expect_eq_sum, smul_eq_mul]
  ring

private theorem forall_iff : (∀ v, loss x y c r w ≤ loss x y c r v) ↔
    ∀ v : FinDist ι, quadraticPart x r w.pmf + linearPart x y c w.pmf ≤
      quadraticPart x r v.pmf + linearPart x y c v.pmf := by
  simp only [loss_eq, add_le_add_iff_right]

private theorem quadraticPart_sub (w v : FinDist ι) : quadraticPart x r (v.pmf - w.pmf) =
    ‖v.expect x - w.expect x‖ ^ 2 + ∑ i, r i * (v.pmf i - w.pmf i) ^ 2 := by
  simp only [quadraticPart_apply, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib,
    FinDist.expect_eq_sum]

/-- With nonnegative ridge coefficients, the quadratic part is nonnegative everywhere. -/
theorem quadraticPart_nonneg (hr : ∀ i, 0 ≤ r i) (f : ι → ℝ) : 0 ≤ quadraticPart x r f := by
  rw [quadraticPart_apply]
  exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hr i) (sq_nonneg _))

/-- The partial derivatives are those of the quadratic program. -/
theorem partialDeriv_eq [DecidableEq ι] (w : FinDist ι) : partialDeriv x y c r w =
    SimplexQuadratic.partialDeriv (quadraticPart x r) (linearPart x y c) w := by
  symm
  funext i
  have h1 : quadraticPart x r (w.pmf + Pi.single i 1) - quadraticPart x r w.pmf -
      quadraticPart x r (Pi.single i 1) =
      2 * ⟪w.expect x, x i⟫ + 2 * (r i * w.pmf i) := by
    have hs : ∑ j, (w.pmf + Pi.single i 1 : ι → ℝ) j • x j = w.expect x + x i := by
      simp [add_smul, Finset.sum_add_distrib, FinDist.expect_eq_sum, Pi.single_apply]
    have hq (j : ι) : r j * (w.pmf + Pi.single i 1 : ι → ℝ) j ^ 2 = r j * w.pmf j ^ 2 +
        (if j = i then 2 * (r i * w.pmf i) + r i else 0) := by
      rcases eq_or_ne j i with rfl | h
      · simp; ring
      · simp [h]
    have hs1 : ∑ j, (Pi.single i 1 : ι → ℝ) j • x j = x i := by simp [Pi.single_apply]
    have hq1 : ∑ j, r j * (Pi.single i 1 : ι → ℝ) j ^ 2 = r i := by
      simp [Pi.single_apply]
    rw [quadraticPart_apply, quadraticPart_apply, quadraticPart_apply, hs, hs1, hq1,
      norm_add_sq_real]
    simp only [hq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ← FinDist.expect_eq_sum]
    ring
  rw [SimplexQuadratic.partialDeriv, QuadraticMap.slope_apply, QuadraticMap.polar, h1]
  simp [linearPart, partialDeriv, inner_sub_left, Fintype.linearCombination_apply, Pi.single_apply]
  ring

/-- Extending each predictor by `z i`, and the target by zero, adds the quadratic penalty
`‖∑ i, w i • z i‖²`. Every positive semidefinite quadratic form of the weights has this form. -/
theorem loss_toLp_prod {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (z : ι → F)
    (w : FinDist ι) :
    loss (fun i ↦ WithLp.toLp 2 (x i, z i)) (WithLp.toLp 2 (y, 0)) c r w =
      loss x y c r w + ‖w.expect z‖ ^ 2 := by
  have h : WithLp.toLp 2 (y, (0 : F)) - w.expect (fun i ↦ WithLp.toLp 2 (x i, z i)) =
      WithLp.toLp 2 (y - w.expect x, -w.expect z) := by
    apply WithLp.ofLp_injective
    simp only [FinDist.expect_eq_sum, WithLp.ofLp_sub, WithLp.ofLp_sum, WithLp.ofLp_smul]
    ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  rw [loss, loss, h, WithLp.prod_norm_sq_eq_of_L2]
  change ‖y - w.expect x‖ ^ 2 + ‖-w.expect z‖ ^ 2 + _ + _ = _
  rw [norm_neg]
  ring

/-- Exact expansion of the criterion around a candidate. -/
theorem loss_sub_loss (w v : FinDist ι) : loss x y c r v - loss x y c r w =
    v.expect (partialDeriv x y c r w) - w.expect (partialDeriv x y c r w) +
      (‖v.expect x - w.expect x‖ ^ 2 + ∑ i, r i * (v.pmf i - w.pmf i) ^ 2) := by
  classical
  rw [← quadraticPart_sub, partialDeriv_eq, ← SimplexQuadratic.add_sub_add_eq, loss_eq, loss_eq]
  ring

/-- A fit exists whenever there is a predictor. No rank or sign condition is needed. -/
theorem exists_forall_loss_le [Nonempty ι] (x : ι → E) (y : E) (c r : ι → ℝ) :
    ∃ w, ∀ v, loss x y c r w ≤ loss x y c r v :=
  (SimplexQuadratic.exists_forall_le (quadraticPart x r) (linearPart x y c)).imp
    fun _ ↦ forall_iff.2

/-- At a fit, the average partial derivative is at most the one in any coordinate, for ridge
coefficients of any sign. -/
theorem expect_partialDeriv_le (h : ∀ v, loss x y c r w ≤ loss x y c r v) (i : ι) :
    w.expect (partialDeriv x y c r w) ≤ partialDeriv x y c r w i := by
  classical
  rw [partialDeriv_eq]
  exact SimplexQuadratic.expect_partialDeriv_le (forall_iff.1 h) i

/-- Weights are optimal iff the average partial derivative is at most the one in any coordinate. -/
theorem forall_loss_le_iff (hr : ∀ i, 0 ≤ r i) : (∀ v, loss x y c r w ≤ loss x y c r v) ↔
    ∀ i, w.expect (partialDeriv x y c r w) ≤ partialDeriv x y c r w i := by
  classical
  rw [forall_iff, SimplexQuadratic.forall_le_iff fun _ ↦ quadraticPart_nonneg hr _,
    ← partialDeriv_eq]

/-- Weights are optimal iff a multiplier bounds every partial derivative from below and equals
those on the support. -/
theorem forall_loss_le_iff_exists (hr : ∀ i, 0 ≤ r i) :
    (∀ v, loss x y c r w ≤ loss x y c r v) ↔
      ∃ t, ∀ i, t ≤ partialDeriv x y c r w i ∧
        (0 < w.pmf i → partialDeriv x y c r w i = t) := by
  rw [forall_loss_le_iff hr, SimplexQuadratic.expect_le_iff_exists]

/-- Under a positive ridge, optimal weights are positive parts at a common threshold. -/
theorem forall_loss_le_iff_threshold (hr : ∀ i, 0 < r i) :
    (∀ v, loss x y c r w ≤ loss x y c r v) ↔
      ∃ t, ∀ i, 2 * (r i * w.pmf i) = max 0 (t - (c i - 2 * ⟪y - w.expect x, x i⟫)) := by
  rw [forall_loss_le_iff_exists fun i ↦ (hr i).le]
  refine exists_congr fun t ↦ forall_congr' fun i ↦ ?_
  rw [partialDeriv]
  rcases (w.nonneg i).eq_or_lt with h0 | h0
  · rw [← h0]
    simp only [mul_zero, add_zero, lt_irrefl, false_imp_iff, and_true, eq_comm (a := (0 : ℝ)),
      max_eq_left_iff, sub_nonpos]
  · have hp := mul_pos (hr i) h0
    constructor
    · rintro ⟨-, h⟩
      rw [max_eq_right] <;> linarith [h h0]
    · intro h
      rcases max_cases 0 (t - (c i - 2 * ⟪y - w.expect x, x i⟫)) with ⟨hm, -⟩ | ⟨hm, -⟩
      · linarith
      · exact ⟨by linarith, fun _ ↦ by linarith⟩

/-- A computable certificate. Given any lower bound `L` on the partial derivatives, the loss at `w`
plus its squared prediction distance and weighted squared weight distance from any competitor is at
most the competitor's loss plus the gap. -/
theorem loss_add_le {L : ℝ} (h : ∀ i, L ≤ partialDeriv x y c r w i) (v : FinDist ι) :
    loss x y c r w + (‖v.expect x - w.expect x‖ ^ 2 + ∑ i, r i * (v.pmf i - w.pmf i) ^ 2) ≤
      loss x y c r v + (w.expect (partialDeriv x y c r w) - L) := by
  have hv := v.expect_mono (fun _ ↦ L) _ h
  rw [FinDist.expect_const] at hv
  linarith [loss_sub_loss (x := x) (y := y) (c := c) (r := r) w v]

/-- The optimality gap of a candidate: its weight-averaged partial derivative minus the smallest
one. It is computed from the candidate alone. -/
noncomputable def gap (x : ι → E) (y : E) (c r : ι → ℝ) (w : FinDist ι) : ℝ :=
  w.expect (partialDeriv x y c r w) - ⨅ i, partialDeriv x y c r w i

/-- The gap is the one of the quadratic program. -/
theorem gap_eq [DecidableEq ι] (w : FinDist ι) : gap x y c r w =
    SimplexQuadratic.gap (quadraticPart x r) (linearPart x y c) w := by
  rw [gap, partialDeriv_eq, SimplexQuadratic.gap]

/-- The gap bounds the excess loss over any competitor, for nonnegative ridge coefficients. -/
theorem loss_le_add_gap (hr : ∀ i, 0 ≤ r i) (v : FinDist ι) :
    loss x y c r w ≤ loss x y c r v + gap x y c r w := by
  classical
  rw [gap_eq, loss_eq, loss_eq]
  linarith [SimplexQuadratic.add_le_add_gap (Q := quadraticPart x r) (c := linearPart x y c)
    (w := w) (fun _ ↦ quadraticPart_nonneg hr _) v]

/-- The gap of a candidate bounds its distances in predictions and in weights from any fit. -/
theorem sq_dist_le_gap (h : ∀ u, loss x y c r v ≤ loss x y c r u) :
    ‖v.expect x - w.expect x‖ ^ 2 + ∑ i, r i * (v.pmf i - w.pmf i) ^ 2 ≤ gap x y c r w := by
  classical
  rw [gap_eq, ← quadraticPart_sub]
  exact SimplexQuadratic.map_sub_le_gap (forall_iff.1 h)

/-- **Stopping early.** The gap of a candidate bounds the error in later predictions that are an
affine function of the predictors: `L` can map them to one outcome or to a path of outcomes. Other
later outcomes have no such bound, since tied fits with gap zero can give them different averages.
After profiling out controls, the predictors here are the residualized ones. -/
theorem sq_norm_expect_sub_le_gap {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (hr : ∀ i, 0 ≤ r i) (h : ∀ u, loss x y c r v ≤ loss x y c r u) (b : F) (L : E →L[ℝ] F) :
    ‖v.expect (fun i ↦ b + L (x i)) - w.expect fun i ↦ b + L (x i)‖ ^ 2 ≤
      ‖L‖ ^ 2 * gap x y c r w := by
  have he (u : FinDist ι) : u.expect (fun i ↦ b + L (x i)) = b + L (u.expect x) := by
    simp only [FinDist.expect_eq_sum, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul,
      u.sum_one, one_smul, map_sum, map_smul]
  have h1 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
    mul_nonneg (hr i) (sq_nonneg (v.pmf i - w.pmf i))
  rw [he, he, add_sub_add_left_eq_sub, ← map_sub]
  calc ‖L (v.expect x - w.expect x)‖ ^ 2
      ≤ (‖L‖ * ‖v.expect x - w.expect x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm _) 2
    _ = ‖L‖ ^ 2 * ‖v.expect x - w.expect x‖ ^ 2 := mul_pow _ _ _
    _ ≤ ‖L‖ ^ 2 * gap x y c r w :=
        mul_le_mul_of_nonneg_left (by linarith [sq_dist_le_gap (w := w) h]) (sq_nonneg _)

/-- Weights are optimal iff their gap is zero. -/
theorem forall_loss_le_iff_gap_eq_zero (hr : ∀ i, 0 ≤ r i) :
    (∀ v, loss x y c r w ≤ loss x y c r v) ↔ gap x y c r w = 0 := by
  classical
  rw [forall_iff, gap_eq,
    SimplexQuadratic.forall_le_iff_gap_eq_zero fun _ ↦ quadraticPart_nonneg hr _]

/-- Excess loss bounds the distances in predictions and in weights from any fit. -/
theorem sq_dist_le (h : ∀ v, loss x y c r w ≤ loss x y c r v) (v : FinDist ι) :
    ‖v.expect x - w.expect x‖ ^ 2 + ∑ i, r i * (v.pmf i - w.pmf i) ^ 2 ≤
      loss x y c r v - loss x y c r w := by
  rw [← quadraticPart_sub, loss_eq, loss_eq, add_sub_add_right_eq_sub]
  exact SimplexQuadratic.map_sub_le (forall_iff.1 h) v

/-- **All fits, given one.** With nonnegative ridge coefficients, other weights are optimal iff they
give the same fitted value, agree with the given ones wherever the ridge is positive, and have the
same linear cost. -/
theorem forall_loss_le_iff_of_forall_loss_le (hr : ∀ i, 0 ≤ r i)
    (h : ∀ u, loss x y c r w ≤ loss x y c r u) :
    (∀ u, loss x y c r v ≤ loss x y c r u) ↔
      v.expect x = w.expect x ∧ (∀ i, 0 < r i → v.pmf i = w.pmf i) ∧ v.expect c = w.expect c := by
  have h0 (i : ι) : 0 ≤ r i * (v.pmf i - w.pmf i) ^ 2 := mul_nonneg (hr i) (sq_nonneg _)
  constructor
  · intro h'
    have h1 := sq_dist_le h v
    have h2 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ h0 i
    have h3 := h' w
    have h4 := sq_nonneg ‖v.expect x - w.expect x‖
    have hx : v.expect x = w.expect x :=
      sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm (by linarith) h4)))
    have hs : ∑ i, r i * (v.pmf i - w.pmf i) ^ 2 = 0 := le_antisymm (by linarith) h2
    have hp (i : ι) : r i * (v.pmf i - w.pmf i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ h0 i).1 hs i (Finset.mem_univ i)
    have he (i : ι) : r i * v.pmf i ^ 2 = r i * w.pmf i ^ 2 := by
      rcases mul_eq_zero.1 (hp i) with h5 | h5
      · rw [h5, zero_mul, zero_mul]
      · rw [sub_eq_zero.1 (sq_eq_zero_iff.1 h5)]
    refine ⟨hx, fun i hi ↦ ?_, ?_⟩
    · exact sub_eq_zero.1 (sq_eq_zero_iff.1 ((mul_eq_zero.1 (hp i)).resolve_left hi.ne'))
    · have h5 := le_antisymm h3 (h v)
      simp only [loss, hx, he] at h5
      linarith
  · rintro ⟨hx, hp, hc⟩ u
    have he (i : ι) : r i * v.pmf i ^ 2 = r i * w.pmf i ^ 2 := by
      rcases (hr i).eq_or_lt with h5 | h5
      · rw [← h5, zero_mul, zero_mul]
      · rw [hp i h5]
    refine le_of_eq_of_le ?_ (h u)
    simp only [loss, hx, hc, he]

/-- Two fits have the same fitted value, even when the weights are not unique. -/
theorem expect_eq_of_forall_loss_le (hr : ∀ i, 0 ≤ r i)
    (h : ∀ u, loss x y c r w ≤ loss x y c r u) (h' : ∀ u, loss x y c r v ≤ loss x y c r u) :
    v.expect x = w.expect x :=
  ((forall_loss_le_iff_of_forall_loss_le hr h).1 h').1

/-- A positive ridge makes the weights unique, even with collinear predictors. -/
theorem eq_of_ridge_pos (hr : ∀ i, 0 < r i)
    (h : ∀ u, loss x y c r w ≤ loss x y c r u) (h' : ∀ u, loss x y c r v ≤ loss x y c r u) :
    v = w :=
  Subtype.ext (funext fun i ↦
    ((forall_loss_le_iff_of_forall_loss_le (fun i ↦ (hr i).le) h).1 h').2.1 i (hr i))

/-- Without a ridge, affinely independent predictors make the weights unique. After profiling out
controls, apply this to the residualized predictors: these can coincide when the original ones are
affinely independent. -/
theorem eq_of_affineIndependent (hx : AffineIndependent ℝ x) (hr : ∀ i, 0 ≤ r i)
    (h : ∀ u, loss x y c r w ≤ loss x y c r u) (h' : ∀ u, loss x y c r v ≤ loss x y c r u) :
    v = w := by
  have he := expect_eq_of_forall_loss_le hr h h'
  rw [FinDist.expect_eq_sum, FinDist.expect_eq_sum] at he
  refine Subtype.ext ((affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ x).1 hx
    v.pmf w.pmf v.sum_one w.sum_one ?_)
  rwa [Finset.affineCombination_eq_linear_combination _ _ _ v.sum_one,
    Finset.affineCombination_eq_linear_combination _ _ _ w.sum_one]

section Profile

open LinearRegression

variable {A : Type*} [AddCommGroup A] [Module ℝ A] (C : A →ₗ[ℝ] E)
  [C.range.HasOrthogonalProjection]

/-- Free linear controls, such as an intercept, are profiled out by residualizing the predictors
and the target. The weights solve the residualized problem, and the control coefficients solve
their normal equations given the weights. -/
theorem forall_profile_le_iff {a : A} :
    (∀ (v : FinDist ι) (a' : A), ‖y - w.expect x - C a‖ ^ 2 + w.expect c + ∑ i, r i * w.pmf i ^ 2 ≤
        ‖y - v.expect x - C a'‖ ^ 2 + v.expect c + ∑ i, r i * v.pmf i ^ 2) ↔
      IsLeastSquaresCoeff C (y - w.expect x) a ∧
        ∀ v, loss (fun i ↦ residualMaker C (x i)) (residualMaker C y) c r w ≤
          loss (fun i ↦ residualMaker C (x i)) (residualMaker C y) c r v := by
  have hM (v : FinDist ι) : residualMaker C (y - v.expect x) =
      residualMaker C y - v.expect fun i ↦ residualMaker C (x i) := by
    simp only [map_sub, FinDist.expect_eq_sum, map_sum, map_smul]
  have h := isMinOn_profile_iff C (fun v : FinDist ι ↦ y - v.expect x)
    (fun v ↦ v.expect c + ∑ i, r i * v.pmf i ^ 2) (a := a) (Set.mem_univ w)
  simp only [isMinOn_iff, Set.mem_prod, Set.mem_univ, and_self, forall_const, Prod.forall, hM,
    ← add_assoc] at h
  rw [forall_comm]
  exact h

/-- The partial derivatives of the residualized criterion, in terms of the original predictors and
the joint residual. -/
theorem partialDeriv_profile {a : A} (ha : IsLeastSquaresCoeff C (y - w.expect x) a) :
    partialDeriv (fun i ↦ residualMaker C (x i)) (residualMaker C y) c r w =
      fun i ↦ c i - 2 * ⟪y - w.expect x - C a, x i⟫ + 2 * (r i * w.pmf i) := by
  have hM : residualMaker C y - w.expect (fun i ↦ residualMaker C (x i)) =
      y - w.expect x - C a := by
    rw [(isLeastSquaresCoeff_iff_fitted_eq_starProjection C _ a).1 ha]
    have h : residualMaker C (y - w.expect x) = y - w.expect x - _ :=
      Submodule.starProjection_orthogonal_val (K := C.range) _
    rw [← h]
    simp only [map_sub, FinDist.expect_eq_sum, map_sum, map_smul]
  funext i
  have hx : ⟪y - w.expect x - C a, residualMaker C (x i)⟫ = ⟪y - w.expect x - C a, x i⟫ := by
    have h : residualMaker C (x i) = x i - C.range.starProjection (x i) :=
      Submodule.starProjection_orthogonal_val (K := C.range) _
    rw [h, inner_sub_right, Submodule.inner_left_of_mem_orthogonal
      (Submodule.starProjection_apply_mem _ _) ha, sub_zero]
  rw [partialDeriv, hM, hx]

/-- Optimality with free linear controls, in terms of the original predictors: the joint residual
is orthogonal to the controls, and a multiplier binds on the support. -/
theorem forall_profile_le_iff_exists (hr : ∀ i, 0 ≤ r i) {a : A} :
    (∀ (v : FinDist ι) (a' : A),
        ‖y - w.expect x - C a‖ ^ 2 + w.expect c + ∑ i, r i * w.pmf i ^ 2 ≤
          ‖y - v.expect x - C a'‖ ^ 2 + v.expect c + ∑ i, r i * v.pmf i ^ 2) ↔
      IsLeastSquaresCoeff C (y - w.expect x) a ∧
        ∃ t, ∀ i, t ≤ c i - 2 * ⟪y - w.expect x - C a, x i⟫ + 2 * (r i * w.pmf i) ∧
          (0 < w.pmf i → c i - 2 * ⟪y - w.expect x - C a, x i⟫ + 2 * (r i * w.pmf i) = t) := by
  rw [forall_profile_le_iff]
  refine and_congr_right fun ha ↦ ?_
  rw [forall_loss_le_iff_exists hr, partialDeriv_profile C ha]

end Profile

end MathEconLib.Statistics.SimplexLeastSquares
