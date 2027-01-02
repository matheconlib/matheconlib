/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Pricing.ValueDistribution.PriceLevels.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Best price against power means of `k + 1` buyer values

Fix an exponent `0 < p < 1`. If the buyer's value `v > 0` has at most `k + 1` possible realizations
and the best posted price earns `R`, then `E[v ^ p] ≤ powerGap p k * R ^ p`, where

`powerGap p 0 = 1`,
`powerGap p (k + 1) = 1 + p / (1 - p) * ((1 - p) * powerGap p k) ^ (1 / p)`.

The bound does not involve the range of the values, and it is attained for every `k`. The constants
increase to `1 / (1 - p)`, the value for the continuous equal-revenue distribution. For `p = 1 / 2`
the recursion is `powerGap (k + 1) = 1 + powerGap k ^ 2 / 4`.

The one-step inequality is the weighted arithmetic–geometric mean inequality (Young's inequality).

## Main definitions

* `powerGap`: the exact constant, by recursion on the number of levels.
* `powerRatio`: the ratios of the extremal equal-revenue distribution.

## Main statements

* `expect_rpow_le`: the upper bound.
* `expect_rpow_levelDist`: the extremal distribution attains the bound.
* `isGreatest_powerGap`: `powerGap p k` is the exact constant for `k + 1` levels.
* `powerGap_half_succ`: the quadratic recursion for `p = 1 / 2`.
* `tendsto_powerGap`: the constants tend to `1 / (1 - p)`.
-/

@[expose] public section

open Filter Finset Real
open MathEconLib.Probability
open scoped Topology

namespace MathEconLib.PriceLevels

variable {α : Type*} [Fintype α] {p : ℝ}

/-- The largest ratio of `E[v ^ p]` to the `p`-th power of revenue with `k + 1` levels. -/
noncomputable def powerGap (p : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => 1 + p / (1 - p) * ((1 - p) * powerGap p k) ^ (1 / p)

@[simp] theorem powerGap_zero (p : ℝ) : powerGap p 0 = 1 := by rw [powerGap]

theorem powerGap_succ (p : ℝ) (k : ℕ) :
    powerGap p (k + 1) = 1 + p / (1 - p) * ((1 - p) * powerGap p k) ^ (1 / p) := by rw [powerGap]

theorem one_le_powerGap (h0 : 0 < p) (h1 : p < 1) (k : ℕ) : 1 ≤ powerGap p k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hq : 0 < 1 - p := sub_pos.mpr h1
    have hA : 0 < powerGap p k := zero_lt_one.trans_le ih
    rw [powerGap_succ]
    have : 0 ≤ p / (1 - p) * ((1 - p) * powerGap p k) ^ (1 / p) := by positivity
    linarith

theorem powerGap_pos (h0 : 0 < p) (h1 : p < 1) (k : ℕ) : 0 < powerGap p k :=
  zero_lt_one.trans_le (one_le_powerGap h0 h1 k)

theorem one_sub_mul_powerGap_lt_one (h0 : 0 < p) (h1 : p < 1) (k : ℕ) :
    (1 - p) * powerGap p k < 1 := by
  have hq : 0 < 1 - p := sub_pos.mpr h1
  induction k with
  | zero => rw [powerGap_zero]; linarith
  | succ k ih =>
    have hA := powerGap_pos h0 h1 k
    have hy : ((1 - p) * powerGap p k) ^ (1 / p) < 1 :=
      rpow_lt_one (by positivity) ih (by positivity)
    have hexpand : (1 - p) * powerGap p (k + 1) =
        (1 - p) + p * ((1 - p) * powerGap p k) ^ (1 / p) := by
      rw [powerGap_succ]
      field_simp
    rw [hexpand]
    nlinarith

/-- For `p = 1 / 2` the constants satisfy a quadratic recursion. -/
theorem powerGap_half_succ (k : ℕ) :
    powerGap (1 / 2) (k + 1) = 1 + powerGap (1 / 2) k ^ 2 / 4 := by
  rw [powerGap_succ, show (1 : ℝ) / (1 / 2) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]
  ring

/-! ### The upper bound -/

private theorem rpow_mul_powerGap_le (h0 : 0 < p) (h1 : p < 1) (k : ℕ) {z : ℝ} (hz : 0 < z) :
    z ^ p * powerGap p k ≤ 1 + z * (p / (1 - p) * ((1 - p) * powerGap p k) ^ (1 / p)) := by
  have hq : 0 < 1 - p := sub_pos.mpr h1
  have hA := powerGap_pos h0 h1 k
  set y := ((1 - p) * powerGap p k) ^ (1 / p) with hy
  have hy0 : 0 < y := by positivity
  have hyp : y ^ p = (1 - p) * powerGap p k := by
    rw [hy, ← rpow_mul (by positivity), one_div_mul_cancel h0.ne', rpow_one]
  have hyoung := geom_mean_le_arith_mean2_weighted h0.le hq.le
    (show 0 ≤ z * y by positivity) zero_le_one (add_sub_cancel p 1)
  rw [one_rpow, mul_one, mul_one, mul_rpow hz.le hy0.le, hyp] at hyoung
  have hscaled : (1 - p) * (z ^ p * powerGap p k) ≤ (1 - p) * (1 + z * (p / (1 - p) * y)) := by
    have : (1 - p) * (1 + z * (p / (1 - p) * y)) = p * (z * y) + (1 - p) := by
      field_simp
      ring
    linarith
  exact le_of_mul_le_mul_left hscaled hq

/-- With at most `k + 1` positive values, none of which earns more than `R` as a price, the
expected `p`-th power of the value is at most `R ^ p * powerGap p k`. -/
theorem expect_rpow_le (h0 : 0 < p) (h1 : p < 1) (d : FinDist α) (v : α → ℝ)
    (hv : ∀ a ∈ d.support, 0 < v a) {R : ℝ}
    (hrev : ∀ a ∈ d.support, postedRevenue d v (v a) ≤ R)
    {k : ℕ} (hcard : #(d.support.image v) ≤ k + 1) :
    d.expect (fun a ↦ v a ^ p) ≤ R ^ p * powerGap p k := by
  have h := expect_le_of_backward (f := fun u ↦ u ^ p)
    (B := fun k M ↦ M * ((R / M) ^ p * powerGap p k)) (R := R) ?_ ?_ d v hv hrev hcard
  · simpa using h
  · intro k u c hu hc huc
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    have hR : 0 < R := (mul_pos hu hc).trans_le huc
    have hle : u ^ p ≤ (R / c) ^ p := rpow_le_rpow hu.le ((le_div_iff₀ hc).mpr huc) h0.le
    exact hle.trans (le_mul_of_one_le_right (by positivity) (one_le_powerGap h0 h1 k))
  · intro k u c M hu hc hM huT
    have hT : 0 < c + M := by positivity
    have hR : 0 < R := (mul_pos hu hT).trans_le huT
    have hle : u ^ p ≤ (R / (c + M)) ^ p := rpow_le_rpow hu.le ((le_div_iff₀ hT).mpr huT) h0.le
    have hsplit : (R / M) ^ p = (R / (c + M)) ^ p * ((c + M) / M) ^ p := by
      rw [← mul_rpow (by positivity) (by positivity)]
      congr 1
      field_simp
    have hyoung := rpow_mul_powerGap_le h0 h1 k (show 0 < (c + M) / M by positivity)
    set L := (R / (c + M)) ^ p
    have hL : 0 ≤ L := by positivity
    set Y := p / (1 - p) * ((1 - p) * powerGap p k) ^ (1 / p) with hY
    have hyoung' : M * (((c + M) / M) ^ p * powerGap p k) ≤ M + (c + M) * Y := by
      calc M * (((c + M) / M) ^ p * powerGap p k)
          ≤ M * (1 + (c + M) / M * Y) := mul_le_mul_of_nonneg_left hyoung hM.le
        _ = M + (c + M) * Y := by field_simp
    have hA : powerGap p (k + 1) = 1 + Y := by rw [powerGap_succ]
    simp only [hsplit, hA]
    calc c * u ^ p + M * (L * ((c + M) / M) ^ p * powerGap p k)
        = c * u ^ p + L * (M * (((c + M) / M) ^ p * powerGap p k)) := by ring
      _ ≤ c * L + L * (M + (c + M) * Y) :=
          add_le_add (mul_le_mul_of_nonneg_left hle hc.le)
            (mul_le_mul_of_nonneg_left hyoung' hL)
      _ = (c + M) * (L * (1 + Y)) := by ring

/-! ### The bound is attained -/

/-- Ratios of the extremal distribution for the `p`-th power of the value. -/
noncomputable def powerRatio (p : ℝ) (k : ℕ) : ℝ := (((1 - p) * powerGap p k) ^ (1 / p))⁻¹

theorem one_lt_powerRatio (h0 : 0 < p) (h1 : p < 1) (k : ℕ) : 1 < powerRatio p k := by
  have hq : 0 < 1 - p := sub_pos.mpr h1
  have hA := powerGap_pos h0 h1 k
  rw [powerRatio]
  exact (one_lt_inv₀ (by positivity)).mpr
    (rpow_lt_one (by positivity) (one_sub_mul_powerGap_lt_one h0 h1 k) (by positivity))

/-- The equal-revenue distribution with ratios `powerRatio p` has `E[v ^ p] = powerGap p k`. -/
theorem expect_rpow_levelDist (h0 : 0 < p) (h1 : p < 1) (k : ℕ) :
    (levelDist (powerRatio p) (one_lt_powerRatio h0 h1) k).expect
      (fun i ↦ levelValue (powerRatio p) k i ^ p) = powerGap p k := by
  have hx := one_lt_powerRatio h0 h1
  have hq : 0 < 1 - p := sub_pos.mpr h1
  induction k with
  | zero => rw [expect_levelDist_zero hx fun u ↦ u ^ p, one_rpow, powerGap_zero]
  | succ k ih =>
    have hA := powerGap_pos h0 h1 k
    have hmul : (fun i ↦ (powerRatio p k * levelValue (powerRatio p) k i) ^ p) =
        powerRatio p k ^ p • fun i ↦ levelValue (powerRatio p) k i ^ p := by
      funext i
      rw [Pi.smul_apply, smul_eq_mul,
        mul_rpow (zero_lt_one.trans (hx k)).le (levelValue_pos hx k i).le]
    have hpow : powerRatio p k ^ p = ((1 - p) * powerGap p k)⁻¹ := by
      rw [powerRatio, inv_rpow (by positivity), ← rpow_mul (by positivity),
        one_div_mul_cancel h0.ne', rpow_one]
    rw [expect_levelDist_succ hx k fun u ↦ u ^ p, hmul, FinDist.expect_smul, ih, one_rpow, hpow,
      powerGap_succ, powerRatio, inv_inv, smul_eq_mul]
    field_simp
    ring

/-- **Exact constant.** Among buyers with `k + 1` positive values against whom no price earns more
than `1`, the largest `p`-th moment of the value is `powerGap p k`. -/
theorem isGreatest_powerGap (h0 : 0 < p) (h1 : p < 1) (k : ℕ) :
    IsGreatest {g : ℝ | ∃ (d : FinDist (Fin (k + 1))) (v : Fin (k + 1) → ℝ),
      (∀ i, 0 < v i) ∧ (∀ r, postedRevenue d v r ≤ 1) ∧ d.expect (fun i ↦ v i ^ p) = g}
      (powerGap p k) := by
  have hx := one_lt_powerRatio h0 h1
  constructor
  · exact ⟨levelDist (powerRatio p) hx k, levelValue (powerRatio p) k, levelValue_pos hx k,
      postedRevenue_levelDist_le_one hx k, expect_rpow_levelDist h0 h1 k⟩
  · rintro g ⟨d, v, hv, hrev, rfl⟩
    have hcard : #(d.support.image v) ≤ k + 1 :=
      Finset.card_image_le.trans ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))
    simpa using expect_rpow_le h0 h1 d v (fun i _ ↦ hv i) (fun i _ ↦ hrev (v i)) hcard

/-! ### The limit -/

theorem powerGap_monotone (h0 : 0 < p) (h1 : p < 1) : Monotone (powerGap p) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  have h := rpow_mul_powerGap_le h0 h1 k one_pos
  rwa [one_rpow, one_mul, one_mul, ← powerGap_succ] at h

/-- As the number of levels grows, the constants increase to `1 / (1 - p)`. -/
theorem tendsto_powerGap (h0 : 0 < p) (h1 : p < 1) :
    Tendsto (powerGap p) atTop (𝓝 (1 / (1 - p))) := by
  have hq : 0 < 1 - p := sub_pos.mpr h1
  have hbdd : BddAbove (Set.range (powerGap p)) := by
    refine ⟨1 / (1 - p), ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [le_div_iff₀ hq, mul_comm]
    exact (one_sub_mul_powerGap_lt_one h0 h1 k).le
  have hlim := tendsto_atTop_ciSup (powerGap_monotone h0 h1) hbdd
  set L := ⨆ k, powerGap p k
  have hL1 : 1 ≤ L := ge_of_tendsto' hlim (one_le_powerGap h0 h1)
  have hLle : (1 - p) * L ≤ 1 :=
    le_of_tendsto' (hlim.const_mul (1 - p)) fun k ↦ (one_sub_mul_powerGap_lt_one h0 h1 k).le
  have hfix : L = 1 + p / (1 - p) * ((1 - p) * L) ^ (1 / p) := by
    refine tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr hlim) ?_
    simp only [powerGap_succ]
    exact (((hlim.const_mul (1 - p)).rpow_const (Or.inr (by positivity))).const_mul _).const_add 1
  -- The fixed-point equation forces equality in Bernoulli's inequality.
  have hLeq : (1 - p) * L = 1 := by
    by_contra hne
    have hs0 : 0 < (1 - p) * L := by positivity
    have hbern := one_add_mul_self_lt_rpow_one_add (s := (1 - p) * L - 1) (p := 1 / p)
      (by linarith) (sub_ne_zero.mpr hne) ((one_lt_div h0).mpr h1)
    rw [add_sub_cancel] at hbern
    set Y := ((1 - p) * L) ^ (1 / p)
    have h2 : (1 - p) * L = (1 - p) + p * Y := by
      calc (1 - p) * L = (1 - p) * (1 + p / (1 - p) * Y) := by rw [← hfix]
        _ = (1 - p) + p * Y := by field_simp
    have h3 : p * (1 + 1 / p * ((1 - p) * L - 1)) < p * Y := mul_lt_mul_of_pos_left hbern h0
    have h4 : p * (1 + 1 / p * ((1 - p) * L - 1)) = p + ((1 - p) * L - 1) := by field_simp
    linarith
  rwa [show 1 / (1 - p) = L by rw [div_eq_iff hq.ne', mul_comm]; exact hLeq.symm]

end MathEconLib.PriceLevels
