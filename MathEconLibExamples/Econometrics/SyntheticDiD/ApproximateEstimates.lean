/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Statistics.SimplexPredictionBounds
public import MathEconLibExamples.Econometrics.SyntheticDiD.Contrasts
public import MathEconLibExamples.Econometrics.SyntheticDiD.Estimator

/-!
# Bounding synthetic DiD estimates from two feasible reports

Suppose a solver returns donor and date weights before attaining either minimum. For each donor,
bound the average of its cell contrasts at every optimal choice of dates. Then bound the averages
of the resulting lower and upper vectors at every optimal choice of donors. Both stages use the
loss with the intercept profiled out and require nonnegative ridge coefficients.

The enclosure allows ties on both axes. Different rows can use different anchors, so the bounds
need not be attained by a common pair of weights. These are deterministic bounds on the outputs
of the fitting procedure with the panel held fixed. They give no sampling or causal guarantee.

The fitting criteria follow Arkhangelsky et al. (2021),
[Synthetic Difference in Differences](https://doi.org/10.1257/aer.20190159), Algorithm 1.
The bounds apply the prediction certificates proposed in
[the discussion on approximate fits](https://github.com/matheconlib/matheconlib/issues/2162).
-/

@[expose] public section

open MathEconLib.Probability MathEconLib.Statistics

namespace MathEconLib.Examples.Econometrics.SyntheticDiD

/-- Two affine bounds in the partial derivatives of one profiled criterion. Each side can
use a different anchor, intercept and nonnegative multiplier. -/
structure FitCertificate (K : Type*) [Fintype K] where
  lowerAnchor : FinDist K
  upperAnchor : FinDist K
  lowerIntercept : ℝ
  upperIntercept : ℝ
  lowerMultiplier : ℝ
  upperMultiplier : ℝ
  lower_nonneg : 0 ≤ lowerMultiplier
  upper_nonneg : 0 ≤ upperMultiplier

/-- The coordinate inequalities and endpoint checks for a feasible report. The lower and upper
payoffs may differ, as they do when bounding a date average separately for each donor. -/
def FitCertificate.Certifies {K J : Type*} [Fintype K] [Fintype J] (d : FitCertificate K)
    (x : K → J → ℝ) (y : J → ℝ) (r : ℝ) (w : FinDist K) (lower upper : K → ℝ)
    (lo hi : ℝ) : Prop :=
  let X := fun k ↦ Profile.centered (x k)
  let Y := Profile.centered y
  let g := SimplexLeastSquares.partialDeriv X Y (fun _ ↦ 0) (fun _ ↦ r)
  let L := SimplexLeastSquares.loss X Y (fun _ ↦ 0) (fun _ ↦ r)
  let budget := fun a ↦ L w - L a + a.expect (g a)
  (∀ k, d.lowerIntercept - d.lowerMultiplier * g d.lowerAnchor k ≤ lower k) ∧
    (∀ k, upper k ≤ d.upperIntercept + d.upperMultiplier * g d.upperAnchor k) ∧
    lo ≤ d.lowerIntercept - d.lowerMultiplier * budget d.lowerAnchor ∧
    d.upperIntercept + d.upperMultiplier * budget d.upperAnchor ≤ hi

variable {C I B A : Type*} [Fintype C] [Fintype I] [Fintype B] [Fintype A]

/-- Row certificates for the date report and a donor certificate for the resulting bounds
enclose every estimate from exact fits under nonnegative ridge on both axes. -/
theorem estimates_subset_Icc_of_certificates (ν : FinDist I) (π : FinDist A)
    (Y : Panel C I B A) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (ω₀ : FinDist C) (l₀ : FinDist B) (lower upper : C → ℝ) {lo hi : ℝ}
    (dates : C → FitCertificate B) (donors : FitCertificate C)
    (ht : ∀ c, let z := fun b ↦ cellPayoff ν π Y (c, b)
      (dates c).Certifies (fun t j ↦ Y (.inl j) (.inl t))
        (fun j ↦ π.expect (fun a ↦ Y (.inl j) (.inr a))) s l₀ z z (lower c) (upper c))
    (hd : donors.Certifies (fun c b ↦ Y (.inl c) (.inl b))
      (fun b ↦ ν.expect (fun i ↦ Y (.inr i) (.inl b))) r ω₀ lower upper lo hi) :
    estimates ν π Y r s ⊆ Set.Icc lo hi := by
  rintro _ ⟨ω, l, a, b, hω, hl, rfl⟩
  rw [contrast_eq_cells]
  unfold timeFit at hl
  have htime := ((Profile.isFit_iff _ _ _ _ _).1 hl).2
  have hrow (c : C) :
      l.expect (fun t ↦ cellPayoff ν π Y (c, t)) ∈ Set.Icc (lower c) (upper c) := by
    obtain ⟨hlower, hupper, hlo, hhi⟩ := ht c
    have h := SimplexLeastSquares.expect_mem_Icc_of_forall_loss_le (fun _ ↦ hs) htime l₀
      (dates c).lowerAnchor (dates c).upperAnchor (dates c).lower_nonneg (dates c).upper_nonneg
      hlower hupper
    exact ⟨hlo.trans h.1, h.2.trans hhi⟩
  unfold unitFit at hω
  have hunit := ((Profile.isFit_iff _ _ _ _ _).1 hω).2 ω₀
  obtain ⟨hlower, hupper, hlo, hhi⟩ := hd
  have h₁ := SimplexLeastSquares.le_expect_of_loss_le (fun _ ↦ hr) hunit
    donors.lowerAnchor donors.lower_nonneg hlower
  have h₂ := SimplexLeastSquares.expect_le_of_loss_le (fun _ ↦ hr) hunit
    donors.upperAnchor donors.upper_nonneg hupper
  exact ⟨(hlo.trans h₁).trans (ω.expect_mono _ _ fun c ↦ (hrow c).1),
    (ω.expect_mono _ _ fun c ↦ (hrow c).2).trans (h₂.trans hhi)⟩

end MathEconLib.Examples.Econometrics.SyntheticDiD
