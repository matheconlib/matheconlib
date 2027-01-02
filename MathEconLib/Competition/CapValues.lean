/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Competition.JointCaps

import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Valuing simultaneous capacity changes

Keep firms, private menus, benefits, loads and damage fixed. Change the vector of caps
from `b` to `b'`. Old prices give an upper bound on the welfare gain and new prices give
a lower bound. Some caps may tighten while others relax. Individual prices need not
fall. Shadow prices measure welfare in the same units as benefits, excluding transfers.

The comparison needs damage support only at the opposite aggregate. To interpret the
two profiles as globally optimal, check support over each feasible set as in
`mem_jointWelfareMaximizers_of_isPriceResponse`. Existence of supporting prices is
separate. The last theorem tests which scalar prices rationalize observed choices,
holding the remaining charge fixed. It concerns private responses alone.

See [the shared caps design](https://github.com/matheconlib/matheconlib/issues/385).
-/

@[expose] public noncomputable section

namespace MathEconLib.Competition.SupportingPrice.Problem

open Finset

variable {I : Type*} {A : I → Type*} {E : Type*} [AddCommGroup E] [Module ℝ E]
  {K : Type*} {P : Problem I A E} {a a' : (i : I) → A i}

section Caps

variable [Fintype I] [Fintype K] {L : K → E →ₗ[ℝ] ℝ} {p p' : E →ₗ[ℝ] ℝ}
  {b b' lam lam' : K → ℝ}

/-- Exact accounting even off equilibrium. The change in welfare is the change in
private payoffs net of charges, less damage above the affine prediction, plus the
priced change in loads. The last term is zero when all priced loads stay fixed. -/
theorem welfare_sub_eq (P : Problem I A E) (p : E →ₗ[ℝ] ℝ) (L : K → E →ₗ[ℝ] ℝ)
    (lam : K → ℝ) (a a' : (i : I) → A i) :
    let q := p + ∑ k, lam k • L k
    P.welfare a' - P.welfare a =
      (∑ i, ((P.benefit i (a' i) - q (P.contribution i (a' i))) -
        (P.benefit i (a i) - q (P.contribution i (a i))))) -
      (P.damage (P.aggregate a') - P.damage (P.aggregate a) -
        p (P.aggregate a' - P.aggregate a)) +
      ∑ k, lam k * (L k (P.aggregate a') - L k (P.aggregate a)) := by
  intro q
  have hq (x : (i : I) → A i) :
      ∑ i, (P.benefit i (x i) - q (P.contribution i (x i))) =
        P.totalBenefit x - (p (P.aggregate x) + ∑ k, lam k * L k (P.aggregate x)) := by
    rw [sum_sub_distrib, ← map_sum]
    simp only [q, totalBenefit, aggregate, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul]
  rw [sum_sub_distrib, hq, hq, map_sub]
  simp only [welfare, mul_sub, sum_sub_distrib]
  linarith

/-- A price-taking response bounds welfare at any privately feasible comparison
meeting the new caps. The original prices must clear the original priced caps. -/
theorem welfare_sub_le_cap_value
    (h : P.IsPriceResponse (p + ∑ k, lam k • L k) a)
    (ha' : a' ∈ P.jointlyFeasibleProfiles L b')
    (hl : ∀ k, 0 ≤ lam k) (hc : ∀ k, lam k * (L k (P.aggregate a) - b k) = 0)
    (hs : P.damage (P.aggregate a) + p (P.aggregate a' - P.aggregate a) ≤
      P.damage (P.aggregate a')) :
    P.welfare a' - P.welfare a ≤ ∑ k, lam k * (b' k - b k) := by
  rw [P.welfare_sub_eq p L lam a a']
  apply le_trans (add_le_of_nonpos_left _)
  · refine sum_le_sum fun k _ ↦ ?_
    linarith [hc k, mul_le_mul_of_nonneg_left (ha'.2 k) (hl k)]
  · exact sub_nonpos.mpr ((sum_nonpos fun i _ ↦
      sub_nonpos.mpr (h.isMaxOn i (ha'.1 i))).trans (by linarith))

/-- The same capacity change priced at the two endpoints brackets the welfare gain. -/
theorem welfare_change_bounds
    (ha : a ∈ P.jointlyFeasibleProfiles L b) (ha' : a' ∈ P.jointlyFeasibleProfiles L b')
    (h : P.IsPriceResponse (p + ∑ k, lam k • L k) a)
    (h' : P.IsPriceResponse (p' + ∑ k, lam' k • L k) a')
    (hl : ∀ k, 0 ≤ lam k) (hl' : ∀ k, 0 ≤ lam' k)
    (hc : ∀ k, lam k * (L k (P.aggregate a) - b k) = 0)
    (hc' : ∀ k, lam' k * (L k (P.aggregate a') - b' k) = 0)
    (hs : P.damage (P.aggregate a) + p (P.aggregate a' - P.aggregate a) ≤
      P.damage (P.aggregate a'))
    (hs' : P.damage (P.aggregate a') + p' (P.aggregate a - P.aggregate a') ≤
      P.damage (P.aggregate a)) :
    (∑ k, lam' k * (b' k - b k)) ≤ P.welfare a' - P.welfare a ∧
    P.welfare a' - P.welfare a ≤ ∑ k, lam k * (b' k - b k) := by
  refine ⟨?_, welfare_sub_le_cap_value h ha' hl hc hs⟩
  have rev := welfare_sub_le_cap_value h' ha hl' hc' hs'
  simp only [mul_sub, sum_sub_distrib] at rev ⊢
  linarith

end Caps

/-- Exact partial identification of one price. A higher load gives a lower bound,
a lower load gives an upper bound, and an unchanged load tests the net gain directly.
The base price `p` may include the other resource charges. No division occurs at ties. -/
theorem isPriceResponse_iff_price_bounds (P : Problem I A E) (p L : E →ₗ[ℝ] ℝ)
    (t : ℝ) (a : (i : I) → A i) :
    P.IsPriceResponse (p + t • L) a ↔ a ∈ P.feasibleProfiles ∧
      ∀ i, ∀ x ∈ P.feasible i,
        let load := L (P.contribution i x) - L (P.contribution i (a i))
        let gain := (P.benefit i x - p (P.contribution i x)) -
          (P.benefit i (a i) - p (P.contribution i (a i)))
        (0 < load → gain / load ≤ t) ∧ (load < 0 → t ≤ gain / load) ∧
          (load = 0 → gain ≤ 0) := by
  have scalar (g d : ℝ) : g ≤ t * d ↔
      (0 < d → g / d ≤ t) ∧ (d < 0 → t ≤ g / d) ∧ (d = 0 → g ≤ 0) := by
    constructor
    · intro h
      exact ⟨fun hd ↦ (div_le_iff₀ hd).mpr h, fun hd ↦ (le_div_iff_of_neg hd).mpr h,
        fun hd ↦ by simpa [hd] using h⟩
    · rintro ⟨hp, hn, hz⟩
      rcases lt_trichotomy 0 d with hd | hd | hd
      · exact (div_le_iff₀ hd).mp (hp hd)
      · simpa [← hd] using hz hd.symm
      · exact (le_div_iff_of_neg hd).mp (hn hd)
  simp only [← scalar]
  constructor
  · intro h
    refine ⟨h.mem_feasible, fun i x hx ↦ ?_⟩
    have hle := h.isMaxOn i hx
    simp only [Set.mem_ofPred_eq, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hle
    linarith
  · rintro ⟨ha, hb⟩
    refine isPriceResponse_iff.mpr fun i ↦ ⟨ha i, fun x hx ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    linarith [hb i x hx]

end MathEconLib.Competition.SupportingPrice.Problem
