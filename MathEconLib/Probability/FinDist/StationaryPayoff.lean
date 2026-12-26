/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect

/-!
# Stationary payoff comparisons

A potential has zero expected drift at stationarity. Given a solution of the baseline
Poisson equation, a change in average payoff is therefore the expected one-step gain
under the new stationary law. This compares specified laws even for periodic chains.
It makes no assertion about existence of a potential or convergence to a stationary law.

## Main statements

* `FinDist.expect_drift_eq_zero`: Stationarity cancels the drift of any potential.
* `FinDist.stationary_payoff_sub`: Exact change for new rewards and transition rows.
* `FinDist.stationary_payoff_sub_le`: A bound using only states in the new support.
-/

public section

namespace MathEconLib.Probability.FinDist

variable {α : Type*} [Fintype α] {μ ν : FinDist α} {P Q : α → FinDist α}

/-- The one-step drift of a vector of state values has zero stationary mean. -/
theorem expect_drift_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (hμ : finMixture μ P = μ) (v : α → V) :
    μ.expect (fun s ↦ (P s).expect v - v s) = 0 := by
  rw [expect_sub, ← expect_finMixture, hμ, sub_self]

/-- A baseline Poisson equation converts the change in stationary payoff into the
new law's average of the immediate reward change and the repriced continuation. -/
theorem stationary_payoff_sub {V : Type*} [AddCommGroup V] [Module ℝ V]
    (hμ : finMixture μ P = μ) (hν : finMixture ν Q = ν)
    (r t v : α → V) {g : V} (h : ∀ s, r s + ((P s).expect v - v s) = g) :
    ν.expect t - μ.expect r =
      ν.expect (fun s ↦ t s - r s + ((Q s).expect v - (P s).expect v)) := by
  have hg : μ.expect r = g := by
    have he := congrArg μ.expect (funext h)
    change μ.expect (r + fun s ↦ (P s).expect v - v s) = μ.expect (fun _ ↦ g) at he
    rwa [μ.expect_add r (fun s ↦ (P s).expect v - v s),
      expect_drift_eq_zero hμ, add_zero, expect_const] at he
  have heq : (fun s ↦ t s - r s + ((Q s).expect v - (P s).expect v)) =
      fun s ↦ (t + fun x ↦ (Q x).expect v - v x) s - g := by
    funext s
    rw [Pi.add_apply, ← h s]
    abel
  rw [heq, expect_sub, ν.expect_add t (fun s ↦ (Q s).expect v - v s),
    expect_drift_eq_zero hν, add_zero, expect_const, hg]

/-- State-dependent upper bounds need only hold on the support of the new law. -/
theorem stationary_payoff_sub_le (hμ : finMixture μ P = μ) (hν : finMixture ν Q = ν)
    (r t v b : α → ℝ) {g : ℝ} (h : ∀ s, r s + ((P s).expect v - v s) = g)
    (hb : ∀ s ∈ ν.support, t s - r s + ((Q s).expect v - (P s).expect v) ≤ b s) :
    ν.expect t - μ.expect r ≤ ν.expect b := by
  rw [stationary_payoff_sub hμ hν r t v h]
  exact ν.expect_mono_of_support _ _ hb

end MathEconLib.Probability.FinDist
