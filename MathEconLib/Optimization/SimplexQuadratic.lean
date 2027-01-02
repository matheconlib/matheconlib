/-
Copyright (c) 2027 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

public import MathEconLib.ForMathlib.Optimization.ConvexQuadratic
public import MathEconLib.Probability.FinDist.Expect
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Quadratic programs over finite distributions

Minimize `Q w + c w` over the probability weights `w` on a finite type, where `Q` is a quadratic
form and `c` is linear. Least squares with weights on the simplex, with or without a ridge penalty,
has this form (`MathEconLib.Statistics.SimplexLeastSquares`). So does mean-variance portfolio
choice without short sales.

Write `g i` for the partial derivative of the objective in the weight of `i`. A candidate is
optimal iff its average partial derivative is no larger than any single one. Equivalently, some
multiplier bounds all of them from below and equals those on the support. No rank condition is
imposed, so ties and singular forms are allowed.

## Main definitions

* `SimplexQuadratic.partialDeriv`: the partial derivative in one weight.
* `SimplexQuadratic.gap`: the weight-averaged partial derivative minus the smallest one. It is
  the Frank–Wolfe gap of the candidate.

## Main statements

* `SimplexQuadratic.exists_forall_le`: a minimizer exists, for any quadratic form.
* `SimplexQuadratic.forall_le_iff`, `SimplexQuadratic.forall_le_iff_exists`: the two forms of the
  optimality condition.
* `SimplexQuadratic.add_le_add_of_le_partialDeriv`: a lower bound on the partial derivatives bounds
  the excess of the objective and the `Q`-distance to any competitor.
* `SimplexQuadratic.add_le_add_gap`, `SimplexQuadratic.map_sub_le_gap`,
  `SimplexQuadratic.forall_le_iff_gap_eq_zero`: the gap bounds the excess of the objective and the
  `Q`-distance to any minimizer, and it is zero exactly at a minimizer.
* `SimplexQuadratic.map_sub_le`: near-optimal weights are near every minimizer in `Q`-distance.
* `SimplexQuadratic.forall_le_iff_of_forall_le`: all minimizers of a semidefinite form, given one.
* `SimplexQuadratic.forall_le_iff_slope_of_forall_le`: the same, for a form that is nonnegative only
  along feasible differences.
* `SimplexQuadratic.eq_of_posDef`: the minimizer is unique when `Q` is positive definite.
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLib.Optimization.SimplexQuadratic

variable {ι : Type*} [Fintype ι]

/-- The weight vectors of finite distributions form a convex set. -/
private theorem convex_range_pmf : Convex ℝ (Set.range (FinDist.pmf (α := ι))) := by
  rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩ a b ha hb hab
  obtain rfl : b = 1 - a := by linarith
  exact ⟨FinDist.mixture ⟨a, ha, by linarith⟩ v w, rfl⟩

private theorem linear_eq_sum [DecidableEq ι] (g : (ι → ℝ) →ₗ[ℝ] ℝ) (v : ι → ℝ) :
    g v = ∑ i, v i * g (Pi.single i 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]

/-- A linear functional at a weight vector is the average of its values at the unit vectors. -/
theorem linear_eq_expect [DecidableEq ι] (g : (ι → ℝ) →ₗ[ℝ] ℝ) (w : FinDist ι) :
    g w.pmf = w.expect fun i ↦ g (Pi.single i 1) :=
  (linear_eq_sum g w.pmf).trans (FinDist.expect_eq_sum _ _).symm

variable (Q : QuadraticMap ℝ (ι → ℝ) ℝ) (c : (ι → ℝ) →ₗ[ℝ] ℝ)

private theorem isMinOn_iff (w : FinDist ι) :
    IsMinOn (fun v ↦ Q v + c v) (Set.range (FinDist.pmf (α := ι))) w.pmf ↔
      ∀ v : FinDist ι, Q w.pmf + c w.pmf ≤ Q v.pmf + c v.pmf :=
  Set.forall_mem_range

/-- A quadratic plus linear function attains its minimum over the weights on a nonempty finite
type. The form may be indefinite. -/
theorem exists_forall_le [Nonempty ι] :
    ∃ w : FinDist ι, ∀ v : FinDist ι, Q w.pmf + c w.pmf ≤ Q v.pmf + c v.pmf := by
  classical
  have hc : Continuous fun v : ι → ℝ ↦ Q v + c v := by
    have h (v : ι → ℝ) : Q v = (∑ i, v i * Q.polarBilin (Pi.single i 1) v) / 2 := by
      have h1 : Q.polarBilin v v = 2 * Q v := by
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, two_smul, two_mul]
      have h2 := linear_eq_sum (Q.polarBilin.flip v) v
      simp only [LinearMap.flip_apply] at h2
      rw [← h2, h1]
      ring
    simp only [h]
    exact ((continuous_finsetSum _ fun i _ ↦ (continuous_apply i).mul
      (LinearMap.continuous_of_finiteDimensional _)).div_const 2).add
      (LinearMap.continuous_of_finiteDimensional c)
  obtain ⟨w, -, hw⟩ := isCompact_univ.exists_isMinOn (s := (Set.univ : Set (FinDist ι)))
    ⟨FinDist.uniform, trivial⟩ (hc.comp continuous_subtype_val).continuousOn
  exact ⟨w, fun v ↦ hw (Set.mem_univ v)⟩

variable [DecidableEq ι]

/-- The partial derivative of `Q + c` in the weight of `i`. -/
def partialDeriv (w : FinDist ι) (i : ι) : ℝ := Q.slope c w.pmf (Pi.single i 1)

/-- The optimality gap of a candidate, also called its Frank–Wolfe gap: its weight-averaged partial
derivative minus the smallest one. It is computed from the candidate alone. -/
noncomputable def gap (w : FinDist ι) : ℝ :=
  w.expect (partialDeriv Q c w) - ⨅ i, partialDeriv Q c w i

variable {Q c} {w : FinDist ι}

/-- The slope toward a competitor is the difference of average partial derivatives. -/
theorem slope_sub (w v : FinDist ι) : Q.slope c w.pmf (v.pmf - w.pmf) =
    v.expect (partialDeriv Q c w) - w.expect (partialDeriv Q c w) := by
  rw [map_sub, linear_eq_expect, linear_eq_expect]
  rfl

/-- Exact expansion of the objective around a candidate. -/
theorem add_sub_add_eq (w v : FinDist ι) : (Q v.pmf + c v.pmf) - (Q w.pmf + c w.pmf) =
    v.expect (partialDeriv Q c w) - w.expect (partialDeriv Q c w) + Q (v.pmf - w.pmf) := by
  rw [Q.add_sub_add_eq, slope_sub]

/-- At a minimizer, the average partial derivative is at most the one in any coordinate. This
needs no condition on `Q`. -/
theorem expect_partialDeriv_le (h : ∀ v : FinDist ι, Q w.pmf + c w.pmf ≤ Q v.pmf + c v.pmf)
    (i : ι) : w.expect (partialDeriv Q c w) ≤ partialDeriv Q c w i := by
  have := QuadraticMap.slope_nonneg_of_isMinOn convex_range_pmf ⟨w, rfl⟩
    ((isMinOn_iff Q c w).2 h) ⟨FinDist.pure i, rfl⟩
  rwa [slope_sub, FinDist.expect_pure, sub_nonneg] at this

/-- A candidate is optimal iff its average partial derivative is at most the one in any coordinate.
-/
theorem forall_le_iff (hQ : ∀ v : FinDist ι, 0 ≤ Q (v.pmf - w.pmf)) :
    (∀ v : FinDist ι, Q w.pmf + c w.pmf ≤ Q v.pmf + c v.pmf) ↔
      ∀ i, w.expect (partialDeriv Q c w) ≤ partialDeriv Q c w i := by
  refine ⟨expect_partialDeriv_le, fun h v ↦ ?_⟩
  have hv := v.expect_mono (fun _ ↦ w.expect (partialDeriv Q c w)) _ h
  rw [FinDist.expect_const] at hv
  linarith [add_sub_add_eq (Q := Q) (c := c) w v, hQ v]

omit [DecidableEq ι] in
/-- The average of a function is a lower bound of it iff some lower bound is attained on the
support. -/
theorem expect_le_iff_exists {g : ι → ℝ} :
    (∀ i, w.expect g ≤ g i) ↔ ∃ t, ∀ i, t ≤ g i ∧ (0 < w.pmf i → g i = t) := by
  constructor
  · intro h
    refine ⟨_, fun i ↦ ⟨h i, fun hi ↦ ?_⟩⟩
    have hz : ∑ j, w.pmf j * (g j - w.expect g) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, w.sum_one, one_mul]
      exact sub_self _
    have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (w.nonneg j) (sub_nonneg.2 (h j))).1 hz i (Finset.mem_univ i)
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hi.ne')
  · rintro ⟨t, ht⟩ i
    calc w.expect g ≤ w.expect fun _ ↦ t :=
          w.expect_mono_of_support _ _ fun j hj ↦ ((ht j).2 (Finset.mem_filter.1 hj).2).le
      _ = t := w.expect_const t
      _ ≤ g i := (ht i).1

/-- A candidate is optimal iff a multiplier bounds every partial derivative from below and equals
those on the support. -/
theorem forall_le_iff_exists (hQ : ∀ v : FinDist ι, 0 ≤ Q (v.pmf - w.pmf)) :
    (∀ v : FinDist ι, Q w.pmf + c w.pmf ≤ Q v.pmf + c v.pmf) ↔
      ∃ t, ∀ i, t ≤ partialDeriv Q c w i ∧ (0 < w.pmf i → partialDeriv Q c w i = t) := by
  rw [forall_le_iff hQ, expect_le_iff_exists]

/-- A computable certificate. Given any lower bound `L` on the partial derivatives, the excess over
a competitor, plus their `Q`-distance, is at most the average partial derivative less `L`. -/
theorem add_le_add_of_le_partialDeriv {L : ℝ} (h : ∀ i, L ≤ partialDeriv Q c w i)
    (v : FinDist ι) : Q w.pmf + c w.pmf + Q (v.pmf - w.pmf) ≤
      Q v.pmf + c v.pmf + (w.expect (partialDeriv Q c w) - L) := by
  have hv := v.expect_mono (fun _ ↦ L) _ h
  rw [FinDist.expect_const] at hv
  linarith [add_sub_add_eq (Q := Q) (c := c) w v]

private theorem add_add_le_add_gap (w v : FinDist ι) : Q w.pmf + c w.pmf + Q (v.pmf - w.pmf) ≤
    Q v.pmf + c v.pmf + gap Q c w :=
  add_le_add_of_le_partialDeriv (fun i ↦ ciInf_le (Set.finite_range _).bddBelow i) v

/-- The gap is nonnegative, for any quadratic form. -/
theorem gap_nonneg (w : FinDist ι) : 0 ≤ gap Q c w := by
  simpa using add_add_le_add_gap (Q := Q) (c := c) w w

/-- The gap bounds the excess of the objective over any competitor. -/
theorem add_le_add_gap (hQ : ∀ v : FinDist ι, 0 ≤ Q (v.pmf - w.pmf)) (v : FinDist ι) :
    Q w.pmf + c w.pmf ≤ Q v.pmf + c v.pmf + gap Q c w := by
  linarith [add_add_le_add_gap (Q := Q) (c := c) w v, hQ v]

/-- The gap of a candidate bounds its `Q`-distance to any minimizer. This needs no condition on
`Q`. -/
theorem map_sub_le_gap {v : FinDist ι}
    (h : ∀ u : FinDist ι, Q v.pmf + c v.pmf ≤ Q u.pmf + c u.pmf) :
    Q (v.pmf - w.pmf) ≤ gap Q c w := by
  linarith [add_add_le_add_gap (Q := Q) (c := c) w v, h w]

/-- A candidate is optimal iff its gap is zero. -/
theorem forall_le_iff_gap_eq_zero (hQ : ∀ v : FinDist ι, 0 ≤ Q (v.pmf - w.pmf)) :
    (∀ v : FinDist ι, Q w.pmf + c w.pmf ≤ Q v.pmf + c v.pmf) ↔ gap Q c w = 0 := by
  constructor
  · intro h
    have : Nonempty ι := by
      by_contra h0
      have := not_nonempty_iff.1 h0
      simpa using w.sum_one
    exact le_antisymm (sub_nonpos.2 (le_ciInf (expect_partialDeriv_le h))) (gap_nonneg w)
  · intro h v
    simpa [h] using add_le_add_gap (c := c) hQ v

omit [DecidableEq ι] in
/-- The excess of the objective over its minimum bounds the `Q`-distance to a minimizer. -/
theorem map_sub_le (h : ∀ v : FinDist ι, Q w.pmf + c w.pmf ≤ Q v.pmf + c v.pmf) (v : FinDist ι) :
    Q (v.pmf - w.pmf) ≤ (Q v.pmf + c v.pmf) - (Q w.pmf + c w.pmf) :=
  QuadraticMap.map_sub_le_of_isMinOn convex_range_pmf ⟨w, rfl⟩ ((isMinOn_iff Q c w).2 h) ⟨v, rfl⟩

/-- **All minimizers, given one,** for a form that is nonnegative along feasible differences: the
weights at zero `Q`-distance with the same average partial derivative. Under this weaker condition
the linear costs can differ. -/
theorem forall_le_iff_slope_of_forall_le (hQ : ∀ v : FinDist ι, 0 ≤ Q (v.pmf - w.pmf))
    (h : ∀ u : FinDist ι, Q w.pmf + c w.pmf ≤ Q u.pmf + c u.pmf) {v : FinDist ι} :
    (∀ u : FinDist ι, Q v.pmf + c v.pmf ≤ Q u.pmf + c u.pmf) ↔
      v.expect (partialDeriv Q c w) = w.expect (partialDeriv Q c w) ∧ Q (v.pmf - w.pmf) = 0 := by
  rw [← isMinOn_iff, QuadraticMap.isMinOn_iff_slope_eq_zero convex_range_pmf ⟨w, rfl⟩
    (Set.forall_mem_range.2 hQ) ((isMinOn_iff Q c w).2 h) ⟨v, rfl⟩, slope_sub, sub_eq_zero]

omit [DecidableEq ι] in
/-- **All minimizers, given one,** for a semidefinite form: the weights that differ from it by a
null vector of `Q` and have the same linear cost. -/
theorem forall_le_iff_of_forall_le (hQ : ∀ f, 0 ≤ Q f) {v : FinDist ι}
    (h : ∀ u : FinDist ι, Q w.pmf + c w.pmf ≤ Q u.pmf + c u.pmf) :
    (∀ u : FinDist ι, Q v.pmf + c v.pmf ≤ Q u.pmf + c u.pmf) ↔
      Q (v.pmf - w.pmf) = 0 ∧ c v.pmf = c w.pmf := by
  rw [← isMinOn_iff]
  exact QuadraticMap.isMinOn_iff_of_isMinOn hQ convex_range_pmf ⟨w, rfl⟩ ((isMinOn_iff Q c w).2 h)
    ⟨v, rfl⟩

omit [DecidableEq ι] in
/-- A positive definite form has at most one minimizer over the weights. -/
theorem eq_of_posDef (hQ : Q.PosDef) {v : FinDist ι}
    (h : ∀ u : FinDist ι, Q w.pmf + c w.pmf ≤ Q u.pmf + c u.pmf)
    (h' : ∀ u : FinDist ι, Q v.pmf + c v.pmf ≤ Q u.pmf + c u.pmf) : v = w :=
  Subtype.ext (sub_eq_zero.1 (hQ.anisotropic _
    ((forall_le_iff_of_forall_le hQ.nonneg h).1 h').1))

end MathEconLib.Optimization.SimplexQuadratic
