/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Differentiation of a fixed interpolation branch of an AR(1) transition

The neighbor indices and quadrature rule are fixed. Grid points, intercept, slope,
and innovation scale may all move. Equal neighbors encode a constant clamped
endpoint. Distinct neighbors allow signed extrapolation. The weights
can be negative. Application to a neighbor-selection implementation requires that
its selected branch agrees locally with these fixed indices.
-/

@[expose] public section

namespace MathEconLib.Examples.Econometrics.AR1Transition

open scoped BigOperators

variable {S Q : Type*} [Fintype S] [Fintype Q] [DecidableEq S]

/-- Position in the interpolation interval, permitting extrapolation. -/
noncomputable def fraction (a b σ : ℝ) (x : S → ℝ) (z : Q → ℝ)
    (lo hi : S → Q → S) (i : S) (q : Q) : ℝ :=
  (a + b * x i + σ * z q - x (lo i q)) / (x (hi i q) - x (lo i q))

/-- Quotient-rule derivative, including moving interval endpoints. -/
noncomputable def fractionDeriv (a b σ : ℝ) (x : S → ℝ)
    (da db dσ : ℝ) (dx : S → ℝ) (z : Q → ℝ)
    (lo hi : S → Q → S) (i : S) (q : Q) : ℝ :=
  ((da + (db * x i + b * dx i) + dσ * z q - dx (lo i q)) *
      (x (hi i q) - x (lo i q)) -
    (a + b * x i + σ * z q - x (lo i q)) * (dx (hi i q) - dx (lo i q))) /
    (x (hi i q) - x (lo i q)) ^ 2

/-- One quadrature node's interpolation coefficients. -/
noncomputable def branch (lo hi : S) (u : ℝ) (j : S) : ℝ :=
  if lo = hi then (if j = lo then 1 else 0)
  else (if j = lo then 1 - u else 0) + (if j = hi then u else 0)

/-- One quadrature node's derivative coefficients. -/
noncomputable def branchDeriv (lo hi : S) (du : ℝ) (j : S) : ℝ :=
  if lo = hi then 0
  else (if j = lo then -du else 0) + (if j = hi then du else 0)

/-- Assembled finite-quadrature AR(1) interpolation matrix. -/
noncomputable def transition (lo hi : S → Q → S) (w z : Q → ℝ)
    (a b σ : ℝ) (x : S → ℝ) (i j : S) : ℝ :=
  ∑ q, w q * branch (lo i q) (hi i q) (fraction a b σ x z lo hi i q) j

/-- Full path derivative of the assembled matrix. -/
noncomputable def transitionDeriv (lo hi : S → Q → S) (w z : Q → ℝ)
    (a b σ : ℝ) (x : S → ℝ) (da db dσ : ℝ) (dx : S → ℝ) (i j : S) : ℝ :=
  ∑ q, w q * branchDeriv (lo i q) (hi i q)
    (fractionDeriv a b σ x da db dσ dx z lo hi i q) j

omit [Fintype S] [Fintype Q] [DecidableEq S] in
theorem hasDerivAt_fraction
    (lo hi : S → Q → S) (z : Q → ℝ)
    (a b σ : ℝ → ℝ) (x : ℝ → S → ℝ) (t da db dσ : ℝ) (dx : S → ℝ)
    (ha : HasDerivAt a da t) (hb : HasDerivAt b db t)
    (hσ : HasDerivAt σ dσ t) (hx : ∀ i, HasDerivAt (fun s => x s i) (dx i) t)
    (i : S) (q : Q) (hgap : x t (hi i q) - x t (lo i q) ≠ 0) :
    HasDerivAt (fun s => fraction (a s) (b s) (σ s) (x s) z lo hi i q)
      (fractionDeriv (a t) (b t) (σ t) (x t) da db dσ dx z lo hi i q) t := by
  simpa [fraction, fractionDeriv] using
    (((ha.fun_add (hb.fun_mul (hx i))).fun_add (hσ.mul_const (z q))).fun_sub (hx (lo i q))).fun_div
      ((hx (hi i q)).fun_sub (hx (lo i q))) hgap

omit [Fintype S] in
theorem hasDerivAt_branch (lo hi : S) (u : ℝ → ℝ) (du t : ℝ) (j : S)
    (hu : HasDerivAt u du t) :
    HasDerivAt (fun s => branch lo hi (u s) j) (branchDeriv lo hi du j) t := by
  by_cases h : lo = hi
  · simpa only [branch, branchDeriv, h, ↓reduceIte] using
      hasDerivAt_const t (if j = lo then (1 : ℝ) else 0)
  · by_cases hjl : j = lo
    · have hjh : j ≠ hi := fun e => h (hjl.symm.trans e)
      simpa only [branch, branchDeriv, h, hjl, hjh, ↓reduceIte, add_zero, zero_sub] using
        (hasDerivAt_const t (1 : ℝ)).fun_sub hu
    · by_cases hjh : j = hi
      · simpa only [branch, branchDeriv, h, Ne.symm h, hjl, hjh, ↓reduceIte, zero_add] using hu
      · simpa only [branch, branchDeriv, h, hjl, hjh, ↓reduceIte, add_zero] using
          hasDerivAt_const t (0 : ℝ)

omit [Fintype S] in
theorem hasDerivAt_transition
    (lo hi : S → Q → S) (w z : Q → ℝ)
    (a b σ : ℝ → ℝ) (x : ℝ → S → ℝ) (t da db dσ : ℝ) (dx : S → ℝ)
    (ha : HasDerivAt a da t) (hb : HasDerivAt b db t)
    (hσ : HasDerivAt σ dσ t) (hx : ∀ i, HasDerivAt (fun s => x s i) (dx i) t)
    (hgap : ∀ i q, lo i q ≠ hi i q → x t (hi i q) - x t (lo i q) ≠ 0)
    (i j : S) :
    HasDerivAt (fun s => transition lo hi w z (a s) (b s) (σ s) (x s) i j)
      (transitionDeriv lo hi w z (a t) (b t) (σ t) (x t) da db dσ dx i j) t := by
  apply HasDerivAt.fun_sum
  intro q _
  by_cases h : lo i q = hi i q
  · simp only [branch, branchDeriv, h, ↓reduceIte, mul_zero]
    exact hasDerivAt_const t _
  · exact (hasDerivAt_branch _ _ _ _ _ j
      (hasDerivAt_fraction lo hi z a b σ x t da db dσ dx ha hb hσ hx i q
        (hgap i q h))).const_mul (w q)

theorem sum_branch (lo hi : S) (u : ℝ) : ∑ j, branch lo hi u j = 1 := by
  by_cases h : lo = hi
  · simp [branch, h]
  · simp [branch, h, Finset.sum_add_distrib]

theorem sum_branchDeriv (lo hi : S) (du : ℝ) : ∑ j, branchDeriv lo hi du j = 0 := by
  by_cases h : lo = hi
  · simp [branchDeriv, h]
  · simp [branchDeriv, h, Finset.sum_add_distrib]

theorem sum_transition (lo hi : S → Q → S) (w z : Q → ℝ)
    (a b σ : ℝ) (x : S → ℝ) (i : S) :
    ∑ j, transition lo hi w z a b σ x i j = ∑ q, w q := by
  simp only [transition]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_branch, mul_one]

theorem sum_transition_eq_one (lo hi : S → Q → S) (w z : Q → ℝ)
    (a b σ : ℝ) (x : S → ℝ) (hw : ∑ q, w q = 1) (i : S) :
    ∑ j, transition lo hi w z a b σ x i j = 1 := by
  rw [sum_transition, hw]

theorem sum_transitionDeriv (lo hi : S → Q → S) (w z : Q → ℝ)
    (a b σ : ℝ) (x : S → ℝ) (da db dσ : ℝ) (dx : S → ℝ) (i : S) :
    ∑ j, transitionDeriv lo hi w z a b σ x da db dσ dx i j = 0 := by
  simp only [transitionDeriv]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_branchDeriv, mul_zero]
  exact Finset.sum_const_zero

end MathEconLib.Examples.Econometrics.AR1Transition
