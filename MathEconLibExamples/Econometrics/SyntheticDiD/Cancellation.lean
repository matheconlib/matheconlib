/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.SyntheticDiD.Estimator
public import MathEconLibExamples.Econometrics.SyntheticDiD.Threshold
import Mathlib.Tactic.Ring

/-!
# When the donor fit cancels from synthetic DiD

A time regression with an intercept predicts the untreated treated-group post
mean from its pre means. The difference between SDID and the resulting effect
is exactly the donor-weighted time residual. Contracting the two normal equations
gives a correction for binding simplex constraints. With positive donor ridge,
zero time ridge and two interior fits, the correction vanishes.

Everything here concerns the estimator on a finite panel. No restriction on
counterfactual outcomes or sampling is required.
-/

@[expose] public noncomputable section

open MathEconLib.Probability

namespace MathEconLib.Examples.Econometrics.SyntheticDiD

variable {C I B A : Type*} [Fintype C] [Fintype I] [Fintype B] [Fintype A]

/-- Treated post mean less the time regression's prediction, including its intercept. -/
def timeRegressionEffect (ν : FinDist I) (l : FinDist B) (π : FinDist A)
    (Y : Panel C I B A) (b : ℝ) : ℝ :=
  ν.expect (fun i ↦ π.expect (fun a ↦ Y (.inr i) (.inr a))) -
    ν.expect (fun i ↦ l.expect (fun t ↦ Y (.inr i) (.inl t))) - b

/-- Predicted minus observed post outcome for each donor. -/
def timeResidual (l : FinDist B) (π : FinDist A) (Y : Panel C I B A) (b : ℝ) : C → ℝ :=
  fun c ↦ b + l.expect (fun t ↦ Y (.inl c) (.inl t)) - π.expect (fun a ↦ Y (.inl c) (.inr a))

/-- The only term that can change the estimate when reweighting donors. -/
theorem contrast_sub_timeRegressionEffect (w : FinDist C) (ν : FinDist I) (l : FinDist B)
    (π : FinDist A) (Y : Panel C I B A) (b : ℝ) :
    contrast w ν l π Y - timeRegressionEffect ν l π Y b =
      w.expect (timeResidual l π Y b) := by
  unfold timeResidual
  simp only [contrast, timeRegressionEffect, expect_sub', expect_add',
    FinDist.expect_const]
  ring

/-- When donor weights depend affinely on a target, one vector of residual
moments suffices for each subsequent effect. In the all-donor ridge formula,
the rows of `slope` are the centered donor rows multiplied by the inverse
small system. A binding date constraint is allowed. -/
theorem contrast_eq_affine_prediction {J : Type*} [Fintype J]
    (w : FinDist C) (ν : FinDist I) (l : FinDist B) (π : FinDist A)
    (Y : Panel C I B A) {s b : ℝ} (hl : timeFit π Y s l b)
    (k : ℝ) (slope : C → J → ℝ) (target : J → ℝ)
    (hw : ∀ c, w.pmf c = k + ∑ j, slope c j * target j) :
    contrast w ν l π Y = timeRegressionEffect ν l π Y b +
      ∑ j, (∑ c, slope c j * timeResidual l π Y b c) * target j := by
  unfold timeFit at hl
  have he : ∑ c, timeResidual l π Y b c = 0 :=
    IsFit.sum_residual_eq_zero _ _ _ hl
  rw [add_comm, ← sub_eq_iff_eq_add, contrast_sub_timeRegressionEffect, FinDist.expect_eq_sum]
  simp only [smul_eq_mul, hw, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, he,
    mul_zero, zero_add, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  ring

omit [Fintype C] in
/-- A coordinatewise lower bound checks every affine score without scanning
donors again. Failure of this sufficient check does not rule out feasibility. -/
theorem affine_score_nonneg {J : Type*} [Fintype J]
    (k : ℝ) (slope : C → J → ℝ) (target lo hi : J → ℝ)
    (hlo : ∀ c j, lo j ≤ slope c j) (hhi : ∀ c j, slope c j ≤ hi j)
    (hsafe : 0 ≤ k + ∑ j, min (lo j * target j) (hi j * target j)) (c : C) :
    0 ≤ k + ∑ j, slope c j * target j := by
  refine hsafe.trans (add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ ?_))
  rcases le_total 0 (target j) with h | h
  · exact min_le_of_left_le (mul_le_mul_of_nonneg_right (hlo c j) h)
  · exact min_le_of_right_le (mul_le_mul_of_nonpos_right (hhi c j) h)

private theorem sum_stationary {D E : Type*} [Fintype D] [Fintype E] (z : D → E → ℝ) (f : D → ℝ)
    (g : E → ℝ) (a : FinDist D) (ρ k : ℝ) (h : D → ℝ)
    (hf : ∑ i, f i = 0)
    (ha : ∀ i, (∑ j, g j * z i j) + ρ * a.pmf i = k + h i) :
    (∑ i, ∑ j, (g j * z i j) * f i) + ρ * a.expect f = ∑ i, h i * f i := by
  have eq := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i _ ↦ congrArg (fun t : ℝ ↦ t * f i) (ha i))
  simp only [add_mul, Finset.sum_mul, Finset.sum_add_distrib, mul_assoc,
    ← Finset.mul_sum, hf, mul_zero, zero_add] at eq
  simpa only [FinDist.expect_eq_sum, smul_eq_mul, mul_assoc] using eq

/-- Pair the two stationarity equations against the opposite residual.
The dual slacks are in half-gradient units. With zero slacks the only
remaining correction comes from the time penalty. -/
theorem residual_correction (x : C → B → ℝ) (w : FinDist C) (l : FinDist B)
    (d : B → ℝ) (e u : C → ℝ) (v : B → ℝ) (r s p q : ℝ)
    (hd : ∑ t, d t = 0) (he : ∑ c, e c = 0)
    (hw : ∀ c, (∑ t, d t * x c t) + r * w.pmf c = p + u c)
    (hl : ∀ t, (∑ c, e c * x c t) + s * l.pmf t = q + v t) :
    r * w.expect e = (∑ c, u c * e c) - (∑ t, v t * d t) + s * l.expect d := by
  have a := sum_stationary x e d w r p u he hw
  have b := sum_stationary (fun t c ↦ x c t) d e l s q v hd hl
  have cross : (∑ c, ∑ t, (d t * x c t) * e c) = ∑ t, ∑ c, (e c * x c t) * d t := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    ring
  rw [cross] at a
  rw [← a, ← b]
  ring

/-- With both fits interior, the regularized time objective contributes the
only correction. The two residuals need not vanish individually. -/
theorem interior_correction (w : FinDist C) (ν : FinDist I) (l : FinDist B) (π : FinDist A)
    (Y : Panel C I B A) {r s a b : ℝ}
    (hw : unitFit ν Y r w a) (hl : timeFit π Y s l b)
    (hwpos : ∀ c, 0 < w.pmf c) (hlpos : ∀ t, 0 < l.pmf t) :
    r * (contrast w ν l π Y - timeRegressionEffect ν l π Y b) =
      s * l.expect (fun t ↦ a + w.expect (fun c ↦ Y (.inl c) (.inl t)) -
        ν.expect (fun i ↦ Y (.inr i) (.inl t))) := by
  unfold unitFit at hw
  unfold timeFit at hl
  obtain ⟨p, _, hp⟩ := IsFit.support_kkt _ _ _ hw
  obtain ⟨q, _, hq⟩ := IsFit.support_kkt _ _ _ hl
  rw [contrast_sub_timeRegressionEffect]
  have h := residual_correction (fun c t ↦ Y (.inl c) (.inl t)) w l
    (fun t ↦ a + w.expect (fun c ↦ Y (.inl c) (.inl t)) -
      ν.expect (fun i ↦ Y (.inr i) (.inl t))) (timeResidual l π Y b)
    (fun _ ↦ 0) (fun _ ↦ 0) r s p q
    (IsFit.sum_residual_eq_zero _ _ _ hw) (IsFit.sum_residual_eq_zero _ _ _ hl)
    (fun c ↦ (hp c (hwpos c)).trans (add_zero p).symm)
    (fun t ↦ (hq t (hlpos t)).trans (add_zero q).symm)
  simpa only [zero_mul, Finset.sum_const_zero, sub_zero, zero_add] using h

/-- The unpenalized time regression alone gives the SDID estimate whenever
both simplex solutions are interior and the donor penalty is positive.
The equality applies to the particular time solution in the hypotheses. -/
theorem contrast_eq_timeRegressionEffect_of_interior
    (w : FinDist C) (ν : FinDist I) (l : FinDist B) (π : FinDist A)
    (Y : Panel C I B A) {r a b : ℝ} (hr : 0 < r)
    (hw : unitFit ν Y r w a) (hl : timeFit π Y 0 l b)
    (hwpos : ∀ c, 0 < w.pmf c) (hlpos : ∀ t, 0 < l.pmf t) :
    contrast w ν l π Y = timeRegressionEffect ν l π Y b := by
  have h := interior_correction w ν l π Y hw hl hwpos hlpos
  rw [zero_mul] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hr.ne')

/-- Holding a particular interior time fit fixed, any two positive donor penalties
that retain all donors give exactly the same effect estimate. -/
theorem contrast_eq_of_interior_ridges
    (w w' : FinDist C) (ν : FinDist I) (l : FinDist B) (π : FinDist A)
    (Y : Panel C I B A) {r r' a a' b : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (hw : unitFit ν Y r w a) (hw' : unitFit ν Y r' w' a') (hl : timeFit π Y 0 l b)
    (hwpos : ∀ c, 0 < w.pmf c) (hwpos' : ∀ c, 0 < w'.pmf c)
    (hlpos : ∀ t, 0 < l.pmf t) :
    contrast w ν l π Y = contrast w' ν l π Y := by
  rw [contrast_eq_timeRegressionEffect_of_interior w ν l π Y hr hw hl hwpos hlpos,
      contrast_eq_timeRegressionEffect_of_interior w' ν l π Y hr' hw' hl hwpos' hlpos]

end MathEconLib.Examples.Econometrics.SyntheticDiD
