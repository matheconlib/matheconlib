/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module


public import MathEconLibExamples.Econometrics.AR1Fit
public import MathEconLibExamples.Econometrics.AR1Transition
public import MathEconLibExamples.Econometrics.RepurchaseFixedPoint

/-!
# A fitted AR(1) repurchase adjoint

Compose the derivative of a clipped autoregression, a finite interpolation kernel,
and the logit Bellman equation for one type and incumbent. The observations are
pairs of successive purchase inclusive values. The grid can move separately.

This is the conditional Bellman block of the fitted model in Mirlind Mustafa's
[MathEconLib #957](https://github.com/matheconlib/matheconlib/pull/957).
The grid construction, holdings recursion and joint inversion are external to it.
See `docs/repurchase-bellman/README.md` for the map to the numerical example.

## References

Gautam Gowrisankaran and Marc Rysman (2012), *Dynamics of Consumer Demand
for New Durable Goods*, *Journal of Political Economy* **120**(6), 1173–1219.
[DOI: 10.1086/669540](https://doi.org/10.1086/669540).
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped NNReal
open MathEconLib.Examples.Econometrics
open AR1Fit AR1Transition BellmanAdjoint RepurchaseBellman

namespace MathEconLib.Examples.Econometrics.AR1Repurchase

variable {S Q Obs : Type*} [Fintype S] [DecidableEq S] [Fintype Q] [Fintype Obs]

/-- Refit the intercept and innovation scale using the clipped slope. -/
def kernel (lo hi : S → Q → S) (w z : Q → ℝ) (c : ℝ) (lag lead : Obs → ℝ)
    (x : S → ℝ) : S → S → ℝ :=
  let b := clippedSlope c lag lead
  transition lo hi w z (intercept lag lead b) b (sigma lag lead b) x

/-- The transition response to the observation path and to movement of the grid. -/
def kernelDeriv (lo hi : S → Q → S) (w z : Q → ℝ) (c : ℝ) (lag lead : Obs → ℝ)
    (x : S → ℝ) (dl dr : Obs → ℝ) (dx : S → ℝ) : S → S → ℝ :=
  let b := clippedSlope c lag lead
  let db := clippedSlopeDerivative c lag lead dl dr
  transitionDeriv lo hi w z (intercept lag lead b) b (sigma lag lead b) x
    (interceptDerivative lag lead dl dr b db) db (sigmaDerivative lag lead dl dr b db) dx

variable (lo hi : S → Q → S) (w z : Q → ℝ) {c t : ℝ}
    {lag lead : ℝ → Obs → ℝ} {dl dr : Obs → ℝ} {x : ℝ → S → ℝ} {dx : S → ℝ}

omit [Fintype S] in
/-- Away from slope kinks, both active caps and interior slopes are allowed. -/
theorem hasDerivAt_kernel
    (hl : ∀ i, HasDerivAt (fun s => lag s i) (dl i) t)
    (hr : ∀ i, HasDerivAt (fun s => lead s i) (dr i) t)
    (hss : centeredSumSquares (lag t) ≠ 0)
    (hc : 0 < c) (hlo : slope (lag t) (lead t) ≠ -c) (hhi : slope (lag t) (lead t) ≠ c)
    (hvar : 0 < residualVariance (lag t) (lead t) (clippedSlope c (lag t) (lead t)))
    (hx : ∀ i, HasDerivAt (fun s => x s i) (dx i) t)
    (hgap : ∀ i q, lo i q ≠ hi i q → x t (hi i q) - x t (lo i q) ≠ 0)
    (i j : S) :
    HasDerivAt (fun s => kernel lo hi w z c (lag s) (lead s) (x s) i j)
      (kernelDeriv lo hi w z c (lag t) (lead t) (x t) dl dr dx i j) t := by
  have hb := clippedSlope_hasDerivAt hl hr hss hc hlo hhi
  obtain ⟨ha, hσ⟩ := fit_hasDerivAt hl hr hb hvar
  exact hasDerivAt_transition lo hi w z _ _ _ x t _ _ _ dx ha hb hσ hx hgap i j

/-- One adjoint serves all parameter directions for the same scalar readout.
The local uniform row bound implies differentiability of the fixed value. -/
theorem adjoint_of_fitted_path
    {β f C : ℝ → ℝ} {v : ℝ → S → ℝ} {dβ df dC : ℝ}
    (hl : ∀ i, HasDerivAt (fun s => lag s i) (dl i) t)
    (hr : ∀ i, HasDerivAt (fun s => lead s i) (dr i) t)
    (hss : centeredSumSquares (lag t) ≠ 0)
    (hc : 0 < c) (hlo : slope (lag t) (lead t) ≠ -c) (hhi : slope (lag t) (lead t) ≠ c)
    (hvar : 0 < residualVariance (lag t) (lead t) (clippedSlope c (lag t) (lead t)))
    (hx : ∀ i, HasDerivAt (fun s => x s i) (dx i) t)
    (hgap : ∀ i q, lo i q ≠ hi i q → x t (hi i q) - x t (lo i q) ≠ 0)
    (hβ : HasDerivAt β dβ t) (hf : HasDerivAt f df t)
    {q : ℝ≥0} (hq : q < 1)
    (hrows : ∀ᶠ s in 𝓝 t, ∀ i,
      ∑ j, |β s * kernel lo hi w z c (lag s) (lead s) (x s) i j| ≤ q)
    (hfix : ∀ᶠ s in 𝓝 t, v s = step (β s) (f s) (x s)
      (kernel lo hi w z c (lag s) (lead s) (x s)) (v s))
    (g : S → ℝ) (hC : HasDerivAt C dC t) :
    let P := kernel lo hi w z c (lag t) (lead t) (x t)
    let dP := kernelDeriv lo hi w z c (lag t) (lead t) (x t) dl dr dx
    ∃! lam, IsAdjoint (jacobian (β t) (f t) (x t) P (v t)) g lam ∧
      HasDerivAt (fun s => C s + ∑ i, g i * v s i)
        (dC + ∑ i, lam i * source (β t) (f t) (x t) P (v t) dβ df dx dP i) t := by
  have hP := hasDerivAt_kernel lo hi w z hl hr hss hc hlo hhi hvar hx hgap
  have hv := RepurchaseFixedPoint.differentiableAt_value hβ hf hx hP hq hrows hfix
  have hb := RepurchaseFixedPoint.rowBound_of_discounted hq hrows.self_of_nhds (f t) (x t) (v t)
  exact adjoint_derivative hβ hf hx hP hv hfix hb g hC

end MathEconLib.Examples.Econometrics.AR1Repurchase
