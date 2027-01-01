/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Pricing.ValueDistribution.PriceLevels.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Best price against the geometric mean of `k + 1` buyer values

Let `R` be the best posted-price revenue against a buyer whose value `v > 0` has at most `k + 1`
possible realizations. Then

`E[log v] ≤ log R + logGap k`, that is, `R ≥ exp (-logGap k) * exp E[log v]`,

where `logGap 0 = 0` and `logGap (k + 1) = exp (logGap k - 1)`. The bound does not involve the
range of the values, and for every `k` it is attained. The guaranteed shares `exp (-logGap k)` of
the geometric mean are `1`, `exp (-1/e) ≈ 0.692`, `≈ 0.588`, and so on, decreasing to `1/e`.

The numbers `logGap k` are the iterates at `0` of `s ↦ exp (s - 1)`, the probability generating
function of the Poisson distribution with mean one. So `logGap k` is the probability that a
critical Poisson branching process is extinct by generation `k`. The shortfall `1 - logGap k` lies
between `1 / (k + 1)` and `2 / (k + 2)`, and `k * (1 - logGap k)` tends to `2`, which is
Kolmogorov's survival estimate in this case.

## Relation to the literature

The bound `R ≥ exp (-1) * exp E[log v]` for arbitrary distributions, with equality only for the
continuous equal-revenue distribution, is due to Tamuz. This file covers finitely many values: it
gives the exact constant for each number of levels and a distribution attaining it.
`MathEconLib.Pricing.ValueDistribution.PriceLevels.LogUniqueness` shows that no other distribution does.

## Main definitions

* `logGap`: the exact gap, by recursion on the number of levels.
* `logRatio`: the ratios of the extremal equal-revenue distribution.

## Main statements

* `expect_log_le`: the upper bound.
* `exists_price_ge_geometric_mean`: a realized value that earns the guaranteed share.
* `exists_price_ge_exp_neg_one_add_inv`: the same with the closed-form share `exp (-1 + 1 / n)`.
* `expect_log_levelDist`: the extremal distribution attains the bound.
* `isGreatest_logGap`: `logGap k` is the exact constant for `k + 1` levels.
* `one_sub_logGap_mem_Icc`: the shortfall from `1`.
* `tendsto_mul_one_sub_logGap`: the shortfall is asymptotic to `2 / k`.

## References

* Omer Tamuz (2013), *A lower bound on seller revenue in single buyer monopoly auctions*,
  *Operations Research Letters* **41**(5), 474–476.
  [DOI: 10.1016/j.orl.2013.05.011](https://doi.org/10.1016/j.orl.2013.05.011).
-/

@[expose] public section

open Filter Finset Real
open MathEconLib.Probability
open scoped Topology

namespace MathEconLib.PriceLevels

variable {α : Type*} [Fintype α]

/-- The largest gap between expected log value and log revenue with `k + 1` levels. -/
noncomputable def logGap : ℕ → ℝ
  | 0 => 0
  | k + 1 => exp (logGap k - 1)

@[simp] theorem logGap_zero : logGap 0 = 0 := by rw [logGap]

theorem logGap_succ (k : ℕ) : logGap (k + 1) = exp (logGap k - 1) := by rw [logGap]

/-- `logGap` iterates the generating function `s ↦ exp (s - 1)` of a mean-one Poisson variable. -/
theorem logGap_eq_iterate (k : ℕ) : logGap k = (fun s ↦ exp (s - 1))^[k] 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [logGap_succ, ih, Function.iterate_succ_apply']

theorem logGap_nonneg (k : ℕ) : 0 ≤ logGap k := by
  cases k with
  | zero => simp
  | succ k => rw [logGap_succ]; exact (exp_pos _).le

theorem logGap_lt_one (k : ℕ) : logGap k < 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [logGap_succ, exp_lt_one_iff]; linarith

/-! ### The upper bound -/

/-- One value: its log is at most log revenue per unit of mass. -/
theorem mul_log_le_base {k : ℕ} {R u c : ℝ} (hu : 0 < u) (hc : 0 < c) (huc : u * c ≤ R) :
    c * log u ≤ c * (log (R / c) + logGap k) := by
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  have := log_le_log hu ((le_div_iff₀ hc).mpr huc)
  linarith [logGap_nonneg k]

/-- Adding a value `u` with mass `c` below values of total mass `M`. -/
theorem mul_log_add_le_step {k : ℕ} {R u c M : ℝ} (hu : 0 < u) (hc : 0 < c) (hM : 0 < M)
    (huT : u * (c + M) ≤ R) :
    c * log u + M * (log (R / M) + logGap k) ≤
      (c + M) * (log (R / (c + M)) + logGap (k + 1)) := by
  have hT : 0 < c + M := by positivity
  have hR : 0 < R := (mul_pos hu hT).trans_le huT
  have hlogu : log u ≤ log (R / (c + M)) := log_le_log hu ((le_div_iff₀ hT).mpr huT)
  have hsplit : log (R / M) = log (R / (c + M)) + log ((c + M) / M) := by
    rw [← log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  have hz : log ((c + M) / M) + logGap k ≤ (c + M) / M * exp (logGap k - 1) := by
    have h := log_le_sub_one_of_pos
      (show 0 < (c + M) / M * exp (logGap k - 1) by positivity)
    rw [log_mul (by positivity) (exp_pos _).ne', log_exp] at h
    linarith
  have hz' : M * (log ((c + M) / M) + logGap k) ≤ (c + M) * exp (logGap k - 1) := by
    calc M * (log ((c + M) / M) + logGap k)
        ≤ M * ((c + M) / M * exp (logGap k - 1)) := mul_le_mul_of_nonneg_left hz hM.le
      _ = (c + M) * exp (logGap k - 1) := by field_simp
  have hcu := mul_le_mul_of_nonneg_left hlogu hc.le
  rw [logGap_succ, hsplit]
  linarith

/-- With at most `k + 1` positive values, none of which earns more than `R` as a price, expected
log value is at most `log R + logGap k`. -/
theorem expect_log_le (d : FinDist α) (v : α → ℝ) (hv : ∀ a ∈ d.support, 0 < v a) {R : ℝ}
    (hrev : ∀ a ∈ d.support, postedRevenue d v (v a) ≤ R)
    {k : ℕ} (hcard : #(d.support.image v) ≤ k + 1) :
    d.expect (fun a ↦ log (v a)) ≤ log R + logGap k := by
  have h := expect_le_of_backward (f := log) (B := fun k M ↦ M * (log (R / M) + logGap k))
    (R := R) (fun _ _ _ hu hc huc ↦ mul_log_le_base hu hc huc)
    (fun _ _ _ _ hu hc hM huT ↦ mul_log_add_le_step hu hc hM huT) d v hv hrev hcard
  simpa using h

/-- **Price guarantee against the geometric mean.** If the buyer's value has at most `k + 1`
realizations, all positive, then some realized value, posted as a price, earns at least the share
`exp (-logGap k)` of the geometric mean of the value. -/
theorem exists_price_ge_geometric_mean (d : FinDist α) (v : α → ℝ)
    (hv : ∀ a ∈ d.support, 0 < v a) {k : ℕ} (hcard : #(d.support.image v) ≤ k + 1) :
    ∃ a ∈ d.support,
      exp (-logGap k) * exp (d.expect fun a ↦ log (v a)) ≤ postedRevenue d v (v a) := by
  obtain ⟨a, ha, hpos, hmax⟩ := exists_best_level d v hv
  refine ⟨a, ha, ?_⟩
  rw [← exp_add, ← le_log_iff_exp_le hpos]
  linarith [expect_log_le d v hv hmax hcard]

/-! ### The bound is attained -/

/-- Ratios of the extremal distribution for expected log value. -/
noncomputable def logRatio (k : ℕ) : ℝ := exp (1 - logGap k)

theorem one_lt_logRatio (k : ℕ) : 1 < logRatio k := by
  rw [logRatio, one_lt_exp_iff]
  linarith [logGap_lt_one k]

/-- The equal-revenue distribution with ratios `logRatio` has expected log value `logGap k`. -/
theorem expect_log_levelDist (k : ℕ) :
    (levelDist logRatio one_lt_logRatio k).expect (fun i ↦ log (levelValue logRatio k i)) =
      logGap k := by
  induction k with
  | zero => rw [expect_levelDist_zero one_lt_logRatio log, log_one, logGap_zero]
  | succ k ih =>
    have hlog : (fun i ↦ log (logRatio k * levelValue logRatio k i)) =
        fun i ↦ (1 - logGap k) + log (levelValue logRatio k i) := by
      funext i
      rw [log_mul (zero_lt_one.trans (one_lt_logRatio k)).ne'
        (levelValue_pos one_lt_logRatio k i).ne', logRatio, log_exp]
    rw [expect_levelDist_succ one_lt_logRatio k log, hlog, FinDist.expect_const_add, ih, log_one,
      logGap_succ, logRatio, ← exp_neg]
    ring_nf

/-- **Exact constant.** Among buyers with `k + 1` positive values against whom no price earns more
than `1`, the largest expected log value is `logGap k`. -/
theorem isGreatest_logGap (k : ℕ) :
    IsGreatest {g : ℝ | ∃ (d : FinDist (Fin (k + 1))) (v : Fin (k + 1) → ℝ),
      (∀ i, 0 < v i) ∧ (∀ p, postedRevenue d v p ≤ 1) ∧ d.expect (fun i ↦ log (v i)) = g}
      (logGap k) := by
  constructor
  · exact ⟨levelDist logRatio one_lt_logRatio k, levelValue logRatio k,
      levelValue_pos one_lt_logRatio k, postedRevenue_levelDist_le_one one_lt_logRatio k,
      expect_log_levelDist k⟩
  · rintro g ⟨d, v, hv, hrev, rfl⟩
    have hcard : #(d.support.image v) ≤ k + 1 :=
      Finset.card_image_le.trans ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))
    simpa using expect_log_le d v (fun i _ ↦ hv i) (fun i _ ↦ hrev (v i)) hcard

/-! ### Size of the constant -/

private theorem inv_one_sub_exp_neg_bounds {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) :
    t⁻¹ + 1 / 2 ≤ (1 - exp (-t))⁻¹ ∧ (1 - exp (-t))⁻¹ ≤ t⁻¹ + (2 - t)⁻¹ := by
  have h2t : 0 < 2 - t := by linarith
  have hD : 0 < 1 - exp (-t) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  constructor
  · have hlog : t ≤ log (1 + 2 * t / (2 - t)) := by
      refine le_trans (le_of_eq ?_)
        (le_log_one_add_of_nonneg (show 0 ≤ 2 * t / (2 - t) by positivity))
      field_simp
      ring
    have hexp : exp t ≤ (2 + t) / (2 - t) := by
      have h := (le_log_iff_exp_le (show 0 < 1 + 2 * t / (2 - t) by positivity)).mp hlog
      refine h.trans_eq ?_
      field_simp
      ring
    have hneg : (2 - t) / (2 + t) ≤ exp (-t) := by
      rw [exp_neg, ← inv_div]
      exact inv_anti₀ (exp_pos t) hexp
    have hub : 1 - exp (-t) ≤ 2 * t / (2 + t) := by
      have : 1 - (2 - t) / (2 + t) = 2 * t / (2 + t) := by
        field_simp
        ring
      linarith
    calc t⁻¹ + 1 / 2 = (2 * t / (2 + t))⁻¹ := by
          field_simp
      _ ≤ (1 - exp (-t))⁻¹ := inv_anti₀ hD hub
  · have hexp : exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
      have hq := quadratic_le_exp_of_nonneg h0.le
      have hqpos : 0 < 1 + t + t ^ 2 / 2 := by positivity
      rw [exp_neg]
      refine (inv_anti₀ hqpos hq).trans ?_
      rw [inv_le_iff_one_le_mul₀ hqpos]
      nlinarith [sq_nonneg (t ^ 2)]
    have hlb : t * (2 - t) / 2 ≤ 1 - exp (-t) := by nlinarith
    calc (1 - exp (-t))⁻¹ ≤ (t * (2 - t) / 2)⁻¹ := inv_anti₀ (by positivity) hlb
      _ = t⁻¹ + (2 - t)⁻¹ := by
          field_simp
          ring

private theorem one_sub_logGap_succ (k : ℕ) :
    1 - logGap (k + 1) = 1 - exp (-(1 - logGap k)) := by
  rw [logGap_succ, neg_sub]

private theorem inv_one_sub_logGap_bounds (k : ℕ) :
    (k : ℝ) / 2 + 1 ≤ (1 - logGap k)⁻¹ ∧ (1 - logGap k)⁻¹ ≤ k + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h0 : 0 < 1 - logGap k := sub_pos.mpr (logGap_lt_one k)
    have h1 : 1 - logGap k ≤ 1 := by linarith [logGap_nonneg k]
    obtain ⟨hlo, hhi⟩ := inv_one_sub_exp_neg_bounds h0 h1
    have hinv : (2 - (1 - logGap k))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    rw [one_sub_logGap_succ]
    push_cast
    constructor <;> linarith [ih.1, ih.2]

/-- The gap with `k + 1` levels falls short of its limit `1` by at least `1 / (k + 1)` and at most
`2 / (k + 2)`. -/
theorem one_sub_logGap_mem_Icc (k : ℕ) :
    1 - logGap k ∈ Set.Icc (1 / ((k : ℝ) + 1)) (2 / ((k : ℝ) + 2)) := by
  have h0 : 0 < 1 - logGap k := sub_pos.mpr (logGap_lt_one k)
  obtain ⟨hlo, hhi⟩ := inv_one_sub_logGap_bounds k
  constructor
  · rw [one_div]
    exact inv_le_of_inv_le₀ h0 hhi
  · have h := inv_anti₀ (show 0 < (k : ℝ) / 2 + 1 by positivity) hlo
    rw [inv_inv] at h
    refine h.trans_eq ?_
    field_simp

/-- **Closed-form price guarantee.** With at most `n` positive values, `n ≥ 1`, some realized value,
posted as a price, earns at least the share `exp (-1 + 1 / n)` of the geometric mean of the value.
This improves the share `exp (-1)`, which holds for every distribution. -/
theorem exists_price_ge_exp_neg_one_add_inv (d : FinDist α) (v : α → ℝ)
    (hv : ∀ a ∈ d.support, 0 < v a) {n : ℕ} (hn : 0 < n) (hcard : #(d.support.image v) ≤ n) :
    ∃ a ∈ d.support,
      exp (-1 + 1 / n) * exp (d.expect fun a ↦ log (v a)) ≤ postedRevenue d v (v a) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨a, ha, h⟩ := exists_price_ge_geometric_mean d v hv hcard
  refine ⟨a, ha, le_trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (exp_pos _).le) h⟩
  have := (one_sub_logGap_mem_Icc k).1
  push_cast
  linarith

/-- As the number of levels grows, the exact gap increases to Tamuz's constant. -/
theorem tendsto_logGap : Tendsto logGap atTop (𝓝 1) := by
  have h0 : Tendsto (fun k : ℕ ↦ 2 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h := squeeze_zero (fun k ↦ (sub_pos.mpr (logGap_lt_one k)).le)
    (fun k ↦ (one_sub_logGap_mem_Icc k).2) h0
  simpa using h.const_sub 1

/-- The shortfall of the gap from `1` is asymptotic to `2 / k`. For the critical Poisson branching
process this is Kolmogorov's survival estimate. -/
theorem tendsto_mul_one_sub_logGap :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * (1 - logGap k)) atTop (𝓝 2) := by
  set u : ℕ → ℝ := fun k ↦ (1 - logGap k)⁻¹ with hu
  have hdiff : Tendsto (fun k ↦ u (k + 1) - u k) atTop (𝓝 (1 / 2)) := by
    have hupper : Tendsto (fun k ↦ (2 - (1 - logGap k))⁻¹) atTop (𝓝 (1 / 2)) := by
      have h : Tendsto (fun k ↦ 2 - (1 - logGap k)) atTop (𝓝 (2 - (1 - 1))) :=
        (tendsto_logGap.const_sub 1).const_sub 2
      have h' := h.inv₀ (by norm_num)
      norm_num at h' ⊢
      exact h'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun k ↦ ?_) (fun k ↦ ?_)
    all_goals
      have h0 : 0 < 1 - logGap k := sub_pos.mpr (logGap_lt_one k)
      have h1 : 1 - logGap k ≤ 1 := by linarith [logGap_nonneg k]
      obtain ⟨hlo, hhi⟩ := inv_one_sub_exp_neg_bounds h0 h1
      simp only [hu, one_sub_logGap_succ k]
      linarith
  have hces : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (u n - u 0)) atTop (𝓝 (1 / 2)) := by
    refine hdiff.cesaro.congr fun n ↦ ?_
    rw [Finset.sum_range_sub]
  have hone : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * u 0) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (u 0)
  have hmain : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * u n) atTop (𝓝 (1 / 2)) := by
    have h := hces.add hone
    rw [add_zero] at h
    refine h.congr fun n ↦ ?_
    ring
  have hinv := hmain.inv₀ (by norm_num)
  rw [show ((1 : ℝ) / 2)⁻¹ = 2 by norm_num] at hinv
  refine hinv.congr fun n ↦ ?_
  simp only [hu, mul_inv, inv_inv]

end MathEconLib.PriceLevels
