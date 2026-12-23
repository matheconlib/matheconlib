/-
Copyright (c) 2026 Mirlind Mustafa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mirlind Mustafa
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Changing weights in nonlinear least squares

Consider a line through a fixed parameter vector. The functions m are unweighted
moments along the line. A new stage applies a fixed linear map R, which can include
whitening and profiling. The derivative data at the same point can be shared across
stages. Residuals and weighted derivatives must be transformed afresh.

We use half the sum of squares. Its directional curvature contains a residual term
in addition to Gauss–Newton curvature. The descent certificate concerns a proposed
step in a quadratic model. It gives no global convergence or floating-point guarantee.
-/

@[expose] public section

namespace MathEconLib.Examples.Econometrics.AdaptiveGMM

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

/-- Differentiate the directional score, separating squared slopes and residual curvature. -/
theorem score_curvature (r v : K → ℝ → ℝ) (a : K → ℝ) (t : ℝ)
    (hr : ∀ k, HasDerivAt (r k) (v k t) t) (hv : ∀ k, HasDerivAt (v k) (a k) t) :
    HasDerivAt (fun x => ∑ k, r k x * v k x)
      ((∑ k, v k t ^ 2) + ∑ k, r k t * a k) t := by
  simp only [sq, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) => (hr k).mul (hv k)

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

/-- A positive blend of two strictly positive curvature models remains a descent
certificate after an injective change of variables, even for a constrained trial. -/
theorem blended_descent {V U : Type*} [Zero V] [Zero U] (q b : V → ℝ) (P : U → V)
    (hq : ∀ v, v ≠ 0 → 0 < q v) (hb : ∀ v, v ≠ 0 → 0 < b v)
    (hi : Function.Injective P) (h0 : P 0 = 0) (u : U) (hu : u ≠ 0)
    {w s : ℝ} (hw : 0 < w) (hw' : w < 1)
    (hstep : s + (w * q (P u) + (1 - w) * b (P u)) / 2 ≤ 0) : s < 0 :=
  descent (add_pos (mul_pos hw (transfer q P hq hi h0 u hu))
    (mul_pos (sub_pos.mpr hw') (transfer b P hb hi h0 u hu))) hstep

end MathEconLib.Examples.Econometrics.AdaptiveGMM
