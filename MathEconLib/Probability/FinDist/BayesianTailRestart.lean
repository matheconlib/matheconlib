/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fixed-prior Bayesian tail-risk recomposition

This is the finite-mixture certificate behind AgriLib's fixed-prior restart
bound, re-expressed using MathEconLib's existing finite distribution API.
The prior must be the mixture of the supplied posterior laws. On every
positive-mass report, a restarted continuation supplies a mean bound against
the comparator's tail envelope at a **common** threshold. This certificate
recomposes with no multiplier at the report step. A factor 1/τ is paid only
when changing the final mean into a capped-tail expectation.

The tail convention is protected probability mass τ, rather than confidence
level 1−τ. For a loss x the upper envelope is
t + E[(x−t)₊]/τ. We use explicitly supplied stochastic tail laws satisfying
τ*q.pmf ≤ p.pmf, rather than introducing a parallel CVaR representation.
The certificate can be used inductively at any observation depth, but the
decision tree, policy feasibility and choice of optimal continuation remain
the consumer's responsibility.

## References

R. T. Rockafellar and S. Uryasev (2000), *Optimization of Conditional Value-at-Risk*,
Journal of Risk 2(3), 21–41. DOI: 10.21314/JOR.2000.038.
The fixed-Bayesian-prior restart argument and sharp agricultural warning example
are derived from Sven Hardy Benson, AgriLib (0BSD), [BayesPrice.lean, PR #35](
https://github.com/Svyable/AgriLib/blob/22e9de333403f2b7b4528847167b5160e978e691/AgriLib/BayesPrice.lean).
No new mathematical priority is claimed.
-/

@[expose] public section
open BigOperators
namespace MathEconLib.Probability.FinDist

variable {S R : Type*} [Fintype S] [Fintype R]

/-- A capped tail law's scaled expectation of a nonnegative payoff is bounded
by the original mean. -/
theorem cap_expect_mul_le (p q : FinDist S) (τ : ℝ) (x : S → ℝ)
    (hcap : ∀ s, τ * q.pmf s ≤ p.pmf s) (hx : ∀ s, 0 ≤ x s) :
    τ * q.expect x ≤ p.expect x := by
  simp only [expect_eq_sum, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hcap s) (hx s)

/-- Every capped tail law is bounded by the comparator's common-threshold
Rockafellar–Uryasev envelope. No optimum or attainment is assumed. -/
theorem tail_law_le_threshold (p q : FinDist S) (τ : ℝ) (x : S → ℝ) (t : ℝ)
    (hτ : 0 < τ) (hcap : ∀ s, τ * q.pmf s ≤ p.pmf s) :
    q.expect x ≤ t + p.expect (fun s ↦ max 0 (x s - t)) / τ := by
  have h := q.expect_mono (fun s ↦ x s - t) _ (fun s ↦ le_max_right 0 (x s - t))
  rw [expect_sub, expect_const] at h
  have hc := cap_expect_mul_le p q τ (fun s ↦ max 0 (x s - t)) hcap
    (fun s ↦ le_max_left 0 (x s - t))
  have hb : q.expect x - t ≤ p.expect (fun s ↦ max 0 (x s - t)) / τ := by
    apply (le_div_iff₀ hτ).2
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left h hτ.le).trans hc
  linarith

/-- A Bayes-plausible finite mixture transports a local common-threshold mean
certificate to the prior with *no* penalty per report. Null reports need no
certificate. This is the compositional step for recursive decision trees. -/
theorem bayesian_restart_mean_le_threshold
    (weights : FinDist R) (posterior : R → FinDist S)
    (x y : S → ℝ) (τ t : ℝ)
    (h : ∀ r, 0 < weights.pmf r →
      (posterior r).expect x ≤ t + (posterior r).expect (fun s ↦ max 0 (y s - t)) / τ) :
    (weights.finMixture posterior).expect x ≤
      t + (weights.finMixture posterior).expect (fun s ↦ max 0 (y s - t)) / τ := by
  rw [expect_finMixture, expect_finMixture]
  have hlin : weights.expect (fun r ↦ t + (posterior r).expect (fun s ↦ max 0 (y s - t)) / τ) =
      t + weights.expect (fun r ↦ (posterior r).expect (fun s ↦ max 0 (y s - t))) / τ := by
    rw [expect_const_add]
    congr 1
    simp only [div_eq_inv_mul]
    exact weights.expect_smul τ⁻¹ (fun r ↦ (posterior r).expect (fun s ↦ max 0 (y s - t)))
  rw [← hlin]
  apply weights.expect_mono_of_support
  intro r hr
  exact h r (by simpa [support] using hr)

/-- The root conversion to a capped tail law incurs the factor τ exactly once.
The shift L permits signed losses. A consumer minimizing the comparator's
envelope can use the minimizing threshold here. -/
theorem bayesian_restart_centered_bound
    (weights : FinDist R) (posterior : R → FinDist S)
    (x y : S → ℝ) (τ t L : ℝ) (q : FinDist S)
    (hL : ∀ s, L ≤ x s)
    (hcap : ∀ s, τ * q.pmf s ≤ (weights.finMixture posterior).pmf s)
    (h : ∀ r, 0 < weights.pmf r →
      (posterior r).expect x ≤ t + (posterior r).expect (fun s ↦ max 0 (y s - t)) / τ) :
    τ * (q.expect x - L) ≤
      t + (weights.finMixture posterior).expect (fun s ↦ max 0 (y s - t)) / τ - L := by
  have hc := cap_expect_mul_le (weights.finMixture posterior) q τ
    (fun s ↦ x s - L) hcap (fun s ↦ sub_nonneg.mpr (hL s))
  rw [expect_sub, expect_const, expect_sub, expect_const] at hc
  exact hc.trans (sub_le_sub_right (bayesian_restart_mean_le_threshold weights posterior x y τ t h) L)

/-- Bounded losses give the additive counterpart to the multiplicative
1/τ bound. The result concerns the supplied comparator threshold, not an
unproved optimum. -/
theorem bayesian_restart_regret_le
    (weights : FinDist R) (posterior : R → FinDist S)
    (x y : S → ℝ) (τ t L H : ℝ) (q : FinDist S)
    (hτ : τ ≤ 1)
    (hx : ∀ s, L ≤ x s ∧ x s ≤ H)
    (hcap : ∀ s, τ * q.pmf s ≤ (weights.finMixture posterior).pmf s)
    (h : ∀ r, 0 < weights.pmf r →
      (posterior r).expect x ≤ t + (posterior r).expect (fun s ↦ max 0 (y s - t)) / τ) :
    q.expect x - (t + (weights.finMixture posterior).expect (fun s ↦ max 0 (y s - t)) / τ)
      ≤ (1 - τ) * (H - L) := by
  have hb := bayesian_restart_centered_bound weights posterior x y τ t L q
    (fun s ↦ (hx s).1) hcap h
  have hh := q.expect_mono x (fun _ ↦ H) (fun s ↦ (hx s).2)
  rw [expect_const] at hh
  nlinarith only [hb, mul_nonneg (sub_nonneg.mpr hτ) (sub_nonneg.mpr hh)]

end MathEconLib.Probability.FinDist
