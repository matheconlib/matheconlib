/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Tactic.Ring

/-!
# Pricing a change at one Markov state

A project changes both the reward and the next-state distribution at one
site. Its stationary value is the local advantage times the new frequency
of visits. A second baseline Poisson equation recovers this frequency from
the original law, including the effect of changed future visits.
-/

namespace MathEconLib.Probability.FinDist

variable {α : Type*} [Fintype α] {μ ν : FinDist α} {P Q : α → FinDist α}
  {r s v u : α → ℝ} {a : α}

public section

/-- Performance difference evaluated under the post-intervention law. -/
theorem stationary_advantage (stat : finMixture ν Q = ν)
    (hv : ∀ i, v i - (P i).expect v = r i - μ.expect r) (s : α → ℝ) :
    ν.expect s - μ.expect r = ν.expect (fun i ↦
      s i - r i + ((Q i).expect v - (P i).expect v)) := by
  have eq : (fun i ↦ s i - r i + ((Q i).expect v - (P i).expect v)) =
      (fun i ↦ s i - μ.expect r - (v i - (Q i).expect v)) := by
    funext i
    linarith only [hv i]
  rw [eq, expect_sub, expect_sub, expect_const, expect_sub, ← expect_finMixture,
    stat, sub_self, sub_zero]

/-- The local advantage must be weighted by the new occupancy, even if
the only change to rewards is a fee paid on visits to a. -/
theorem single_site_advantage (stat : finMixture ν Q = ν)
    (hv : ∀ i, v i - (P i).expect v = r i - μ.expect r)
    (rows : ∀ i, i ≠ a → Q i = P i) (pay : ∀ i, i ≠ a → s i = r i) :
    ν.expect s - μ.expect r =
      ν.pmf a * (s a - r a + ((Q a).expect v - (P a).expect v)) := by
  rw [stationary_advantage stat hv, expect_eq_sum, Finset.sum_eq_single a]
  · rfl
  · intro i _ hi
    rw [rows i hi, pay i hi, sub_self, sub_self, add_zero, smul_zero]
  · simp

variable [DecidableEq α]

/-- Frequency identity before division, valid even if a was never visited
under the original stationary law. -/
theorem single_site_frequency (stat : finMixture ν Q = ν)
    (rows : ∀ i, i ≠ a → Q i = P i)
    (hu : ∀ i, u i - (P i).expect u = (if i = a then 1 else 0) - μ.pmf a) :
    ν.pmf a * (1 - ((Q a).expect u - (P a).expect u)) = μ.pmf a := by
  let f := fun i ↦ if i = a then (1 : ℝ) else 0
  have mass (d : FinDist α) : d.expect f = d.pmf a := by
    simp [f, expect_eq_sum, smul_eq_mul]
  have h : ∀ i, u i - (P i).expect u = f i - μ.expect f := by
    rw [mass]
    exact hu
  have e := single_site_advantage stat h rows (s := f) (fun _ _ ↦ rfl)
  rw [mass, mass, sub_self, zero_add] at e
  linarith only [e]

/-- The feedback denominator is strictly positive whenever the site had
positive mass. No irreducibility of the changed kernel is required. -/
theorem single_site_denominator (stat : finMixture ν Q = ν)
    (rows : ∀ i, i ≠ a → Q i = P i)
    (hu : ∀ i, u i - (P i).expect u = (if i = a then 1 else 0) - μ.pmf a)
    (ha : 0 < μ.pmf a) :
    0 < 1 - ((Q a).expect u - (P a).expect u) := by
  have e := single_site_frequency stat rows hu
  exact pos_of_mul_pos_right (e.symm ▸ ha : 0 < ν.pmf a *
    (1 - ((Q a).expect u - (P a).expect u))) (ν.nonneg a)

/-- Exact value of a one-row intervention using only baseline potentials
and the proposed local changes on the right-hand side. -/
theorem single_site_value (stat : finMixture ν Q = ν)
    (rows : ∀ i, i ≠ a → Q i = P i) (pay : ∀ i, i ≠ a → s i = r i)
    (hv : ∀ i, v i - (P i).expect v = r i - μ.expect r)
    (hu : ∀ i, u i - (P i).expect u = (if i = a then 1 else 0) - μ.pmf a)
    (ha : 0 < μ.pmf a) :
    ν.expect s - μ.expect r =
      μ.pmf a * (s a - r a + ((Q a).expect v - (P a).expect v)) /
        (1 - ((Q a).expect u - (P a).expect u)) := by
  rw [single_site_advantage stat hv rows pay,
    eq_div_iff (single_site_denominator stat rows hu ha).ne', mul_right_comm,
    single_site_frequency stat rows hu]

/-- Exact test for recovering a recurring fixed cost k. -/
theorem single_site_break_even (stat : finMixture ν Q = ν)
    (rows : ∀ i, i ≠ a → Q i = P i) (pay : ∀ i, i ≠ a → s i = r i)
    (hv : ∀ i, v i - (P i).expect v = r i - μ.expect r)
    (hu : ∀ i, u i - (P i).expect u = (if i = a then 1 else 0) - μ.pmf a)
    (ha : 0 < μ.pmf a) (k : ℝ) :
    μ.expect r + k ≤ ν.expect s ↔
      k * (1 - ((Q a).expect u - (P a).expect u)) ≤
        μ.pmf a * (s a - r a + ((Q a).expect v - (P a).expect v)) := by
  rw [add_comm, ← le_sub_iff_add_le, single_site_value stat rows pay hv hu ha,
    le_div_iff₀ (single_site_denominator stat rows hu ha)]

end

end MathEconLib.Probability.FinDist
