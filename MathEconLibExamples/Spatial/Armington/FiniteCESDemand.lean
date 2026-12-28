/-
Copyright (c) 2026 Feng Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Feng Lin
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.FieldSimp

/-!
# CES demand with finitely many goods

A household with elasticity of substitution `σ > 1` spends a budget `E > 0` on a nonempty finite
set of goods at positive prices `p`. `optimal_iff_spending_eq_share` shows that a nonnegative bundle
is optimal exactly when it exhausts the budget and spending on each good is proportional to
`p i ^ (1 - σ)`.
The comparison covers every affordable nonnegative bundle, including those with zero quantities.

Utility and spending are finite sums, so each good has positive weight. A continuum of goods would
replace the sums with integrals and determine demand only almost everywhere. This file does not
cover that case.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace MathEconLib.Examples.Spatial.Armington.FiniteCES

variable {Good : Type*} [Fintype Good]

/-- Strict tangent-line bound for a concave power at `x₀ > 0`, including `x = 0`. -/
private lemma rpow_lt_tangent {ρ x x₀ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hx : 0 ≤ x) (hx₀ : 0 < x₀) (hne : x ≠ x₀) :
    x ^ ρ < x₀ ^ ρ + ρ * x₀ ^ (ρ - 1) * (x - x₀) := by
  have hs : -1 ≤ x / x₀ - 1 := by linarith [div_nonneg hx hx₀.le]
  have hs' : x / x₀ - 1 ≠ 0 := by
    rw [sub_ne_zero]; exact fun h => hne ((div_eq_one_iff_eq hx₀.ne').1 h)
  have h := rpow_one_add_lt_one_add_mul_self hs hs' hρ0 hρ1
  rw [add_sub_cancel, Real.div_rpow hx hx₀.le, div_lt_iff₀ (Real.rpow_pos_of_pos hx₀ ρ)] at h
  have hx1 : x₀ ^ ρ = x₀ ^ (ρ - 1) * x₀ := by
    rw [← Real.rpow_add_one hx₀.ne', sub_add_cancel]
  calc x ^ ρ < (1 + ρ * (x / x₀ - 1)) * x₀ ^ ρ := h
    _ = x₀ ^ ρ + ρ * x₀ ^ (ρ - 1) * (x - x₀) := by rw [hx1]; field_simp

/-- A positive bundle `c` that satisfies the first-order condition with multiplier `lam` beats every
other nonnegative bundle `c'` that costs no more. -/
private theorem sum_rpow_lt_of_firstOrderCondition {ρ lam : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hlam : 0 ≤ lam) {p c c' : Good → ℝ} (hc : ∀ i, 0 < c i)
    (hfirst : ∀ i, c i ^ (ρ - 1) = lam * p i) (hc' : ∀ i, 0 ≤ c' i)
    (hcost : ∑ i, p i * c' i ≤ ∑ i, p i * c i) (hne : c' ≠ c) :
    ∑ i, c' i ^ ρ < ∑ i, c i ^ ρ := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
  have hle : ∀ i, c' i ^ ρ ≤ c i ^ ρ + ρ * c i ^ (ρ - 1) * (c' i - c i) := fun i => by
    by_cases h : c' i = c i
    · simp [h]
    · exact (rpow_lt_tangent hρ0 hρ1 (hc' i) (hc i) h).le
  calc ∑ i, c' i ^ ρ < ∑ i, (c i ^ ρ + ρ * c i ^ (ρ - 1) * (c' i - c i)) :=
        sum_lt_sum (fun i _ => hle i) ⟨j, mem_univ j, rpow_lt_tangent hρ0 hρ1 (hc' j) (hc j) hj⟩
    _ = ∑ i, c i ^ ρ + ρ * lam * (∑ i, p i * c' i - ∑ i, p i * c i) := by
        rw [sum_add_distrib, ← sum_sub_distrib, mul_sum]
        congr 1
        exact sum_congr rfl fun i _ => by rw [hfirst i]; ring
    _ ≤ ∑ i, c i ^ ρ := by
        nlinarith [mul_nonneg (mul_nonneg hρ0.le hlam) (sub_nonneg.2 hcost)]

/-- CES utility from finitely many goods, for nonnegative quantities `c` and `σ > 1`. -/
noncomputable def cesUtility (σ : ℝ) (c : Good → ℝ) : ℝ :=
  (∑ i, c i ^ ((σ - 1) / σ)) ^ (σ / (σ - 1))

/-- Marshallian CES demand for good `i` with budget `E` at prices `p`. -/
private noncomputable def cesDemand (σ E : ℝ) (p : Good → ℝ) (i : Good) : ℝ :=
  E / (∑ k, p k ^ (1 - σ)) * p i ^ (-σ)

variable {σ E : ℝ} {p : Good → ℝ}

/-- Spending on each good is its CES share of the budget. -/
private lemma price_mul_cesDemand (hp : ∀ i, 0 < p i) (i : Good) :
    p i * cesDemand σ E p i = E * p i ^ (1 - σ) / ∑ k, p k ^ (1 - σ) := by
  rw [cesDemand, sub_eq_add_neg, Real.rpow_add (hp i), Real.rpow_one]; ring

variable [Nonempty Good]

private lemma sum_rpow_pos (hp : ∀ i, 0 < p i) (r : ℝ) : 0 < ∑ k, p k ^ r :=
  sum_pos (fun k _ => Real.rpow_pos_of_pos (hp k) r) univ_nonempty

private lemma cesDemand_pos (hE : 0 < E) (hp : ∀ i, 0 < p i) (i : Good) :
    0 < cesDemand σ E p i :=
  mul_pos (div_pos hE (sum_rpow_pos hp _)) (Real.rpow_pos_of_pos (hp i) _)

/-- The demand exhausts the budget. -/
private lemma sum_price_mul_cesDemand (hp : ∀ i, 0 < p i) :
    ∑ i, p i * cesDemand σ E p i = E := by
  simp_rw [price_mul_cesDemand hp]
  rw [← sum_div, ← mul_sum, mul_div_cancel_right₀ _ (sum_rpow_pos hp _).ne']

/-- Demand strictly beats every other affordable nonnegative bundle. -/
private theorem cesUtility_lt_cesDemand (hσ : 1 < σ) (hE : 0 < E) (hp : ∀ i, 0 < p i)
    {c : Good → ℝ} (hc : ∀ i, 0 ≤ c i) (hcost : ∑ i, p i * c i ≤ E)
    (hne : c ≠ cesDemand σ E p) : cesUtility σ c < cesUtility σ (cesDemand σ E p) := by
  have hσ0 : 0 < σ := by linarith
  have hW := sum_rpow_pos hp (1 - σ)
  refine Real.rpow_lt_rpow (sum_nonneg fun i _ => Real.rpow_nonneg (hc i) _) ?_
    (div_pos hσ0 (by linarith))
  refine sum_rpow_lt_of_firstOrderCondition
    (lam := (E / ∑ k, p k ^ (1 - σ)) ^ ((σ - 1) / σ - 1)) (p := p)
    (div_pos (by linarith) hσ0) ((div_lt_one hσ0).2 (by linarith))
    (Real.rpow_nonneg (div_pos hE hW).le _) (cesDemand_pos hE hp) (fun i => ?_) hc
    (by rwa [sum_price_mul_cesDemand hp]) hne
  rw [cesDemand, Real.mul_rpow (div_pos hE hW).le (Real.rpow_nonneg (hp i).le _),
    ← Real.rpow_mul (hp i).le, show -σ * ((σ - 1) / σ - 1) = 1 by field_simp; ring, Real.rpow_one]

/-- For a nonempty finite set of goods, `σ > 1`, a positive budget, and positive prices, a
nonnegative bundle maximizes utility over the entire budget set exactly when spending on each good
equals its CES share of the budget. -/
theorem optimal_iff_spending_eq_share (hσ : 1 < σ) (hE : 0 < E) (hp : ∀ i, 0 < p i)
    {c : Good → ℝ} (hc : ∀ i, 0 ≤ c i) :
    ((∑ i, p i * c i ≤ E) ∧
        ∀ c' : Good → ℝ, (∀ i, 0 ≤ c' i) → ∑ i, p i * c' i ≤ E →
          cesUtility σ c' ≤ cesUtility σ c) ↔
      ∀ i, p i * c i = E * p i ^ (1 - σ) / ∑ k, p k ^ (1 - σ) := by
  constructor
  · rintro ⟨hb, hopt⟩ i
    by_cases h : c = cesDemand σ E p
    · rw [h, price_mul_cesDemand hp]
    · exact absurd
        (hopt _ (fun i => (cesDemand_pos hE hp i).le) (sum_price_mul_cesDemand hp).le)
        (cesUtility_lt_cesDemand hσ hE hp hc hb h).not_ge
  · intro h
    obtain rfl : c = cesDemand σ E p := funext fun i =>
      mul_left_cancel₀ (hp i).ne' ((h i).trans (price_mul_cesDemand hp i).symm)
    refine ⟨(sum_price_mul_cesDemand hp).le, fun c' hc' hcost => ?_⟩
    by_cases hne : c' = cesDemand σ E p
    · rw [hne]
    · exact (cesUtility_lt_cesDemand hσ hE hp hc' hcost hne).le

end MathEconLib.Examples.Spatial.Armington.FiniteCES
