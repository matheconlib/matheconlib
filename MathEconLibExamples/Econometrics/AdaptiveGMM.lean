/-
Copyright (c) 2026 Mirlind Mustafa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mirlind Mustafa
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Changing weights in nonlinear least squares

Along a line in parameter space, each GMM stage maps unweighted moments `m` to
residuals `R m`. The stage weight is `W = RᵀR`. We hold `R` fixed along the line,
so continuously updated weights are outside the scope of these results.

Stages can reuse derivatives at the same parameter point when the unweighted
moment map `m` stays the same. Each stage recomputes its weighted residual and
score. If profiling a nuisance parameter with new weights changes `m` itself,
the derivatives of `m` must also be recomputed.

`score_curvature` is a pointwise product rule. When the slopes agree with the
residual derivatives in a neighborhood, `objective_curvature` gives the second
derivative of half the sum of squares as the sum of the Gauss–Newton term and
the residual curvature term. The descent certificate concerns the slope of a
proposed step. A line search and global convergence are outside its scope.
-/

@[expose] public section

namespace MathEconLib.Examples.Econometrics.AdaptiveGMM

open Filter Topology

variable {I K : Type*} [Fintype I]

/-- Reuse an unweighted directional derivative for any fixed stage map, even rectangular. -/
theorem reweight (R : K → I → ℝ) (m : I → ℝ → ℝ) (d : I → ℝ) (t : ℝ)
    (hm : ∀ i, HasDerivAt (m i) (d i) t) (k : K) :
    HasDerivAt (fun x => ∑ i, R k i * m i x) (∑ i, R k i * d i) t :=
  HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => (hm i).const_mul (R k i)

variable [Fintype K]

/-- The score of a stage uses the same derivative data but the new residual and map. -/
theorem score (R : K → I → ℝ) (m : I → ℝ → ℝ) (d : I → ℝ) (t : ℝ)
    (hm : ∀ i, HasDerivAt (m i) (d i) t) :
    HasDerivAt (fun x => ∑ k, (∑ i, R k i * m i x) ^ 2 / 2)
      (∑ k, (∑ i, R k i * m i t) * (∑ i, R k i * d i)) t := by
  apply HasDerivAt.fun_sum
  intro k _
  have h := reweight R m d t hm k
  rw [show (fun x => (∑ i, R k i * m i x) ^ 2 / 2) =
    (fun x => (∑ i, R k i * m i x) * (∑ i, R k i * m i x) / 2) by
      funext x; rw [sq]]
  convert (h.mul h).div_const 2 using 1
  ring

/-- Product rule for the sum of `r k * v k` when `v k t` is the slope of `r k` at `t`. -/
theorem score_curvature (r v : K → ℝ → ℝ) (a : K → ℝ) (t : ℝ)
    (hr : ∀ k, HasDerivAt (r k) (v k t) t) (hv : ∀ k, HasDerivAt (v k) (a k) t) :
    HasDerivAt (fun x => ∑ k, r k x * v k x)
      ((∑ k, v k t ^ 2) + ∑ k, r k t * a k) t := by
  simp only [sq, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) => (hr k).mul (hv k)

/-- The second directional derivative of half the sum of squares when each
`v k` is the derivative of `r k` throughout a neighborhood of `t`. -/
theorem objective_curvature (r v : K → ℝ → ℝ) (a : K → ℝ) (t : ℝ)
    (hr : ∀ k, ∀ᶠ x in 𝓝 t, HasDerivAt (r k) (v k x) x)
    (hv : ∀ k, HasDerivAt (v k) (a k) t) :
    HasDerivAt (deriv fun x => ∑ k, r k x ^ 2 / 2)
      ((∑ k, v k t ^ 2) + ∑ k, r k t * a k) t := by
  refine (score_curvature r v a t (fun k => (hr k).self_of_nhds) hv).congr_of_eventuallyEq ?_
  filter_upwards [eventually_all.2 hr] with x hx
  refine (HasDerivAt.fun_sum fun k _ => ?_).deriv
  convert ((hx k).fun_pow 2).div_const 2 using 1
  ring

/-- Comparing a trial with the feasible zero step certifies strict descent of the
linear part whenever the trial has strictly positive quadratic curvature. -/
theorem descent {slope curvature : ℝ} (hpos : 0 < curvature)
    (hmodel : slope + curvature / 2 ≤ 0) : slope < 0 := by
  linarith

/-- An injective change of coordinates preserves positivity of a curvature form. -/
theorem transfer {V U : Type*} [Zero V] [Zero U] (q : V → ℝ) (P : U → V)
    (hpos : ∀ v, v ≠ 0 → 0 < q v) (hinj : Function.Injective P) (hzero : P 0 = 0)
    (u : U) (hu : u ≠ 0) : 0 < q (P u) :=
  hpos _ fun h => hu (hinj (h.trans hzero.symm))

/-- If a nonzero trial matches or improves on the zero step in the blended model,
the positive weight on `b` ensures descent even when the Gauss–Newton term vanishes. -/
theorem blended_descent {V U : Type*} [Zero V] [Zero U] (q b : V → ℝ) (P : U → V)
    (hq : ∀ v, v ≠ 0 → 0 ≤ q v) (hb : ∀ v, v ≠ 0 → 0 < b v)
    (hi : Function.Injective P) (h0 : P 0 = 0) (u : U) (hu : u ≠ 0)
    {w s : ℝ} (hw : 0 ≤ w) (hw' : w < 1)
    (hstep : s + (w * q (P u) + (1 - w) * b (P u)) / 2 ≤ 0) : s < 0 := by
  refine descent (transfer (fun v => w * q v + (1 - w) * b v) P ?_ hi h0 u hu) hstep
  exact fun v hv => add_pos_of_nonneg_of_pos (mul_nonneg hw (hq v hv))
    (mul_pos (sub_pos.mpr hw') (hb v hv))

end MathEconLib.Examples.Econometrics.AdaptiveGMM
