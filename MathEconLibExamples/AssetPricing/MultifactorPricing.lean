/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Moments
import Mathlib.Tactic.Linarith

/-!
# Multifactor pricing and portfolio risk

All traded payoffs here are excess payoffs. Normalize the discount factor to mean one.
Its affine representation and the Euler equations are hypotheses. Neither positivity
nor existence of a pricing kernel follows from the variance decomposition.

The loadings solve covariance normal equations. They need not be unique. Both factor
and residual correlations are retained, including for signed portfolios.
See Cochrane, *Asset Pricing* (2005), chapters 1 and 6.
-/

@[expose] public section

namespace MathEconLibExamples.MultifactorPricing

open MathEconLib.Probability
open Fintype (linearCombination)

variable {Ω K A : Type*} [Fintype Ω] [Fintype K] [Fintype A]
variable (d : FinDist Ω) (F : K → Ω → ℝ)

/-- The Euler equation for an excess payoff gives its covariance price.
The coefficients absorb the minus sign in the discount factor. -/
theorem covariance_price (m x : Ω → ℝ) (b : K → ℝ) (c : ℝ)
    (hm : d.expect m = 1) (ha : m + linearCombination ℝ F b = fun _ ↦ c)
    (hx : d.expect (m * x) = 0) :
    d.expect x = d.covariance (linearCombination ℝ F b) x := by
  have h := congrArg (d.covariance x) ha
  rw [map_add, d.covariance_comm x m, d.covariance_comm x (linearCombination ℝ F b),
    d.covariance_apply m, hx, hm, d.covariance_apply x, d.expect_const] at h
  have hc : x * (fun _ ↦ c) = c • x := by
    ext ω
    simp [mul_comm]
  rw [hc, d.expect_smul, smul_eq_mul] at h
  linarith

private theorem orthogonal_sum (r : Ω → ℝ) (b : K → ℝ)
    (ho : ∀ k, d.covariance (F k) r = 0) :
    d.covariance (linearCombination ℝ F b) r = 0 := by
  rw [d.covariance_comm, Fintype.linearCombination_apply, map_sum]
  exact Finset.sum_eq_zero fun k _ ↦ by
    rw [map_smul, d.covariance_comm, ho, smul_zero]

/-- For traded factors the premium is the loading-weighted sum of factor premia.
Orthogonality alone would not force a zero residual mean. -/
theorem beta_price (m x : Ω → ℝ) (b β : K → ℝ) (c : ℝ)
    (hm : d.expect m = 1) (ha : m + linearCombination ℝ F b = fun _ ↦ c)
    (hx : d.expect (m * x) = 0) (hf : ∀ k, d.expect (m * F k) = 0)
    (ho : ∀ k, d.covariance (F k) (x - linearCombination ℝ F β) = 0) :
    d.expect x = ∑ k, β k * d.expect (F k) := by
  have hz := orthogonal_sum d F _ b ho
  rw [map_sub, sub_eq_zero] at hz
  rw [covariance_price d F m x b c hm ha hx, hz,
    Fintype.linearCombination_apply ℝ F β, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [map_smul, smul_eq_mul, covariance_price d F m (F k) b c hm ha (hf k)]

/-- Expand all covariance terms, including off-diagonal terms for correlated factors. -/
theorem variance_linearCombination (β : K → ℝ) :
    d.variance (linearCombination ℝ F β) =
      ∑ k, β k * ∑ j, β j * d.covariance (F k) (F j) := by
  rw [FinDist.variance, Fintype.linearCombination_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, smul_eq_mul, d.covariance_comm, map_sum]
  simp only [map_smul, smul_eq_mul]

/-- The unexplained variance is exactly the risk of the hedged position. -/
theorem variance_split (x : Ω → ℝ) (β : K → ℝ)
    (ho : ∀ k, d.covariance (F k) (x - linearCombination ℝ F β) = 0) :
    d.variance x = d.variance (linearCombination ℝ F β) +
      d.variance (x - linearCombination ℝ F β) := by
  let y := linearCombination ℝ F β
  have hz : d.covariance y (x - y) = 0 := orthogonal_sum d F _ β ho
  change d.covariance x x = d.covariance y y + d.covariance (x - y) (x - y)
  rw [map_sub] at hz
  rw [map_sub, d.covariance_comm (x - y) x, d.covariance_comm (x - y) y, map_sub, map_sub,
    d.covariance_comm x y]
  linarith

/-- Exact spanning on support is equivalent to exhausting total variance when
the factor hedge matches the expected payoff. -/
theorem variance_eq_iff_replication (x : Ω → ℝ) (β : K → ℝ)
    (ho : ∀ k, d.covariance (F k) (x - linearCombination ℝ F β) = 0)
    (he : d.expect x = ∑ k, β k * d.expect (F k)) :
    d.variance x = d.variance (linearCombination ℝ F β) ↔
      ∀ ω ∈ d.support, x ω = linearCombination ℝ F β ω := by
  have hz : d.expect (x - linearCombination ℝ F β) = 0 := by
    change d.expectLinearMap (x - linearCombination ℝ F β) = 0
    rw [map_sub, sub_eq_zero, d.expectLinearMap_apply x, he,
      Fintype.linearCombination_apply, map_sum]
    simp only [map_smul, smul_eq_mul, FinDist.expectLinearMap_apply]
  rw [variance_split d F x β ho, add_eq_left, d.variance_eq_zero_iff, hz]
  simp only [Pi.sub_apply, sub_eq_zero]

variable (X : A → Ω → ℝ) (B : A → K → ℝ) (w : A → ℝ)

omit [Fintype Ω] in
/-- Hedging commutes with portfolio formation, including short positions. -/
theorem portfolio_residual :
    linearCombination ℝ X w - linearCombination ℝ F (linearCombination ℝ B w) =
      linearCombination ℝ (fun i ↦ X i - linearCombination ℝ F (B i)) w := by
  simp only [Fintype.linearCombination_apply ℝ X, Fintype.linearCombination_apply ℝ B,
    Fintype.linearCombination_apply ℝ (fun i ↦ X i - linearCombination ℝ F (B i)),
    map_sum, map_smul, smul_sub, Finset.sum_sub_distrib]

private theorem portfolio_orthogonal
    (ho : ∀ i k, d.covariance (F k) (X i - linearCombination ℝ F (B i)) = 0) :
    ∀ k, d.covariance (F k)
      (linearCombination ℝ X w - linearCombination ℝ F (linearCombination ℝ B w)) = 0 := by
  intro k
  rw [portfolio_residual, Fintype.linearCombination_apply, map_sum]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, ho, smul_zero]

/-- The residual term is the variance of a portfolio of errors. Each residual need
only be uncorrelated with the factors, never with the other residuals. -/
theorem portfolio_variance
    (ho : ∀ i k, d.covariance (F k) (X i - linearCombination ℝ F (B i)) = 0) :
    d.variance (linearCombination ℝ X w) =
      d.variance (linearCombination ℝ F (linearCombination ℝ B w)) +
      d.variance (linearCombination ℝ (fun i ↦ X i - linearCombination ℝ F (B i)) w) := by
  rw [← portfolio_residual]
  exact variance_split d F _ _ (portfolio_orthogonal d F X B w ho)

/-- Asset-level Euler equations and normal equations suffice for portfolio pricing
and for the support criterion for a perfect hedge. -/
theorem portfolio_pricing_and_replication (m : Ω → ℝ) (b : K → ℝ) (c : ℝ)
    (hm : d.expect m = 1) (ha : m + linearCombination ℝ F b = fun _ ↦ c)
    (hx : ∀ i, d.expect (m * X i) = 0) (hf : ∀ k, d.expect (m * F k) = 0)
    (ho : ∀ i k, d.covariance (F k) (X i - linearCombination ℝ F (B i)) = 0) :
    let x := linearCombination ℝ X w
    let β := linearCombination ℝ B w
    d.expect x = ∑ k, β k * d.expect (F k) ∧
      (d.variance x = d.variance (linearCombination ℝ F β) ↔
        ∀ ω ∈ d.support, x ω = linearCombination ℝ F β ω) := by
  have hp : d.expect (m * linearCombination ℝ X w) = 0 := by
    change d.expectLinearMap (m * linearCombination ℝ X w) = 0
    rw [Fintype.linearCombination_apply, Finset.mul_sum, map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [mul_smul_comm, map_smul, d.expectLinearMap_apply, hx, smul_zero]
  have hr := portfolio_orthogonal d F X B w ho
  have he := beta_price d F _ _ b _ c hm ha hp hf hr
  exact ⟨he, variance_eq_iff_replication d F _ _ hr he⟩

end MathEconLibExamples.MultifactorPricing
