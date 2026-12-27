/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Polynomial GMM with two lifted coefficients

A fixed weighting matrix and moment vector `y - a*x - b*z` yield a quadratic
criterion in freely chosen coefficients. The structural restriction `a = v`,
`b = v²`, with variance `v = σ²`, yields a polynomial of degree at most four.
Its global minimum on a nonempty bounded variance interval occurs at an endpoint
or a zero of its cubic derivative. The derivative may vanish identically.

These are finite-sample algebra and optimization results. The moment expansion,
validity of instruments, and applicability to a demand model are separate premises.
-/

@[expose] public section

namespace MathEconLib.Examples.Econometrics.MixedLogitPolynomialGMM

open scoped BigOperators

/-- Six coefficients of the unrestricted lifted quadratic. -/
structure Quadratic where
  c : ℝ
  a : ℝ
  b : ℝ
  aa : ℝ
  ab : ℝ
  bb : ℝ

/-- The unrestricted two-coefficient criterion. -/
def Quadratic.lifted (q : Quadratic) (a b : ℝ) : ℝ :=
  q.c + q.a*a + q.b*b + q.aa*a^2 + q.ab*a*b + q.bb*b^2

/-- The structural variance criterion, of degree at most four. -/
def Quadratic.quartic (q : Quadratic) (v : ℝ) : ℝ :=
  q.c + q.a*v + (q.b + q.aa)*v^2 + q.ab*v^3 + q.bb*v^4

/-- The derivative polynomial, of degree at most three. -/
def Quadratic.cubic (q : Quadratic) (v : ℝ) : ℝ :=
  q.a + 2*(q.b + q.aa)*v + 3*q.ab*v^2 + 4*q.bb*v^3

/-- Restricting the lifted coefficients gives exactly the quartic. -/
theorem Quadratic.lifted_restrict (q : Quadratic) (v : ℝ) :
    q.lifted v (v^2) = q.quartic v := by
  unfold lifted quartic
  ring

/-- The standard deviation parameter enters through its nonnegative square. -/
theorem Quadratic.sigma_restrict (q : Quadratic) (σ : ℝ) :
    q.lifted (σ^2) (σ^4) = q.quartic (σ^2) := by
  have h : σ^4 = (σ^2)^2 := by ring
  rw [h, q.lifted_restrict]

/-- Exact derivative, including all lower-degree degeneracies. -/
theorem Quadratic.hasDerivAt_quartic (q : Quadratic) (v : ℝ) :
    HasDerivAt q.quartic (q.cubic v) v := by
  unfold quartic cubic
  convert (((hasDerivAt_const v q.c).add ((hasDerivAt_id v).const_mul q.a)).add
    (((hasDerivAt_id v).pow 2).const_mul (q.b + q.aa))).add
    (((hasDerivAt_id v).pow 3).const_mul q.ab) |>.add
    (((hasDerivAt_id v).pow 4).const_mul q.bb) using 1
  · ext t
    simp only [Pi.add_apply, Pi.pow_apply, id_eq]
  · simp only [id_eq]
    ring

/-- Compactness and Fermat identify a globally minimizing candidate. No strict
positivity or nondegeneracy of the weighting matrix is needed. -/
theorem Quadratic.exists_global_candidate (q : Quadratic) (V : ℝ) (hV : 0 ≤ V) :
    ∃ v ∈ Set.Icc 0 V, (∀ w ∈ Set.Icc 0 V, q.quartic v ≤ q.quartic w) ∧
      (v = 0 ∨ v = V ∨ q.cubic v = 0) := by
  have hc : Continuous q.quartic := by unfold quartic; fun_prop
  obtain ⟨v, hv, hm⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr hV) hc.continuousOn
  refine ⟨v, hv, hm, ?_⟩
  by_cases h0 : v = 0
  · exact Or.inl h0
  by_cases h1 : v = V
  · exact Or.inr (Or.inl h1)
  right; right
  exact (hm.isLocalMin (Icc_mem_nhds (lt_of_le_of_ne hv.1 (Ne.symm h0))
    (lt_of_le_of_ne hv.2 h1))).hasDerivAt_eq_zero (q.hasDerivAt_quartic v)

/-- A feasible point that compares favorably against all candidates is a global
minimizer, even with infinitely many stationary candidates (a constant objective). -/
theorem Quadratic.global_of_candidate_comparison (q : Quadratic) (V v : ℝ)
    (hV : 0 ≤ V) (hv : v ∈ Set.Icc 0 V)
    (h : ∀ w ∈ Set.Icc 0 V, w = 0 ∨ w = V ∨ q.cubic w = 0 →
      q.quartic v ≤ q.quartic w) :
    v ∈ Set.Icc 0 V ∧ IsMinOn q.quartic (Set.Icc 0 V) v := by
  refine ⟨hv, ?_⟩
  obtain ⟨u, hu, hmin, hc⟩ := q.exists_global_candidate V hV
  intro w hw
  exact (h u hu hc).trans (hmin w hw)

/-- Fixed-weight finite GMM; symmetry and positivity are unnecessary for the expansion. -/
def weightedObjective {K : Type*} [Fintype K] (W : K → K → ℝ)
    (y x z : K → ℝ) (a b : ℝ) : ℝ :=
  ∑ i, ∑ j, (y i - a*x i - b*z i)*W i j*(y j - a*x j - b*z j)

/-- Quadratic coefficients computed directly from the fixed moment columns. -/
def coefficients {K : Type*} [Fintype K] (W : K → K → ℝ)
    (y x z : K → ℝ) : Quadratic where
  c := ∑ i, ∑ j, y i*W i j*y j
  a := ∑ i, ∑ j, -(x i*W i j*y j + y i*W i j*x j)
  b := ∑ i, ∑ j, -(z i*W i j*y j + y i*W i j*z j)
  aa := ∑ i, ∑ j, x i*W i j*x j
  ab := ∑ i, ∑ j, (x i*W i j*z j + z i*W i j*x j)
  bb := ∑ i, ∑ j, z i*W i j*z j

/-- The unrestricted lifted criterion is exactly quadratic in its two coefficients. -/
theorem weightedObjective_eq_lifted {K : Type*} [Fintype K]
    (W : K → K → ℝ) (y x z : K → ℝ) (a b : ℝ) :
    weightedObjective W y x z a b = (coefficients W y x z).lifted a b := by
  unfold weightedObjective coefficients Quadratic.lifted
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The fixed-weight structural criterion is a quartic in variance. -/
theorem weightedObjective_eq_quartic {K : Type*} [Fintype K]
    (W : K → K → ℝ) (y x z : K → ℝ) (v : ℝ) :
    weightedObjective W y x z v (v^2) = (coefficients W y x z).quartic v := by
  rw [weightedObjective_eq_lifted, Quadratic.lifted_restrict]

/-- Identity-weight least squares with target `(0,1)` and identity columns. -/
def counterexample (a b : ℝ) : ℝ := a^2 + (b-1)^2

/-- The unrestricted least-squares solution has zero loss. -/
theorem counterexample_unrestricted :
    counterexample 0 1 = 0 ∧ ∀ a b, counterexample 0 1 ≤ counterexample a b := by
  constructor
  · norm_num [counterexample]
  · intro a b
    simp only [counterexample]
    nlinarith [sq_nonneg a, sq_nonneg (b-1)]

/-- The unrestricted optimum violates the structural parabola. -/
theorem counterexample_infeasible : ¬ ∃ v : ℝ, v = 0 ∧ v^2 = 1 := by
  rintro ⟨v, rfl, h⟩
  norm_num at h

/-- Every structurally feasible point has loss at least three quarters, hence
strictly greater loss than the unrestricted optimum. -/
theorem counterexample_strict_gap (v : ℝ) :
    (3:ℝ)/4 ≤ counterexample v (v^2) ∧
      counterexample 0 1 < counterexample v (v^2) := by
  have h := sq_nonneg (v^2 - (1:ℝ)/2)
  simp only [counterexample]
  constructor <;> nlinarith

end MathEconLib.Examples.Econometrics.MixedLogitPolynomialGMM
