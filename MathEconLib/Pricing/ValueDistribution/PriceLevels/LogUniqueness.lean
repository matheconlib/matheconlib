/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Pricing.ValueDistribution.PriceLevels.LogSurplus

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The buyer attaining the exact geometric-mean gap is unique

`isGreatest_logGap` says that a buyer with at most `k + 1` positive values, none of which earns
more than `R` as a price, has expected log value at most `log R + logGap k`. This file shows that
only one value distribution attains the bound: the equal-revenue distribution `levelDist logRatio`,
with all values scaled by `R`. In particular the buyer has exactly `k + 1` values.

## Main statements

* `support_eq_of_expect_log_eq`: the realized values of an attaining buyer.
* `valueMass_eq_of_expect_log_eq`: their probabilities.
* `expect_log_lt_of_card_le`: with at most `k` values the bound for `k + 1` values is strict.
-/

@[expose] public section

open Finset Real
open MathEconLib.Probability

namespace MathEconLib.PriceLevels

variable {α : Type*} [Fintype α]

theorem logGap_strictMono : StrictMono logGap := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have hne : logGap k - 1 ≠ 0 := by linarith [logGap_lt_one k]
  rw [logGap_succ]
  linarith [add_one_lt_exp hne]

/-- Equality in the one-step inequality forces both the lowest value and the mass ratio. -/
private theorem eq_of_step {k : ℕ} {R u c M t : ℝ} (hu : 0 < u) (hc : 0 < c) (hM : 0 < M)
    (huT : u * (c + M) ≤ R) (ht : t ≤ M * (log (R / M) + logGap k))
    (heq : (c + M) * (log (R / (c + M)) + logGap (k + 1)) ≤ c * log u + t) :
    u = R / (c + M) ∧ c + M = M * logRatio k ∧ M * (log (R / M) + logGap k) ≤ t := by
  have hT : 0 < c + M := by positivity
  have hR : 0 < R := (mul_pos hu hT).trans_le huT
  have hle : u ≤ R / (c + M) := (le_div_iff₀ hT).mpr huT
  have hlogu : log u ≤ log (R / (c + M)) := log_le_log hu hle
  have hcu := mul_le_mul_of_nonneg_left hlogu hc.le
  have hsplit : log (R / M) = log (R / (c + M)) + log ((c + M) / M) := by
    rw [← log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  set z := (c + M) / M * exp (logGap k - 1) with hz
  have hz0 : 0 < z := by positivity
  have hlogz : log z = log ((c + M) / M) + (logGap k - 1) := by
    rw [hz, log_mul (by positivity) (exp_pos _).ne', log_exp]
  have hMz : M * z = (c + M) * logGap (k + 1) := by
    rw [hz, logGap_succ]
    field_simp
  have hlogz' : M * log z ≤ M * (z - 1) :=
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hz0) hM.le
  -- The three slacks are nonnegative and sum to at most zero.
  have hsum : c * (log (R / (c + M)) - log u) + M * (z - 1 - log z) +
      (M * (log (R / M) + logGap k) - t) ≤ 0 := by
    rw [hsplit, hlogz]
    linarith
  have hz1 : z = 1 := by
    by_contra hne
    have := mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos hz0 hne) hM
    linarith
  refine ⟨?_, ?_, by linarith⟩
  · refine le_antisymm hle (not_lt.mp fun hlt ↦ ?_)
    have := mul_lt_mul_of_pos_left (log_lt_log hu hlt) hc
    linarith
  · have hexp : exp (logGap k - 1) * logRatio k = 1 := by
      rw [logRatio, ← exp_add, show logGap k - 1 + (1 - logGap k) = 0 by ring, exp_zero]
    have hzM : (c + M) * exp (logGap k - 1) = M := by
      have h : (c + M) / M * exp (logGap k - 1) = 1 := hz1
      field_simp at h
      linarith
    calc c + M = (c + M) * exp (logGap k - 1) * logRatio k := by rw [mul_assoc, hexp, mul_one]
      _ = M * logRatio k := by rw [hzM]

/-- The unnormalized form of `expect_log_le`. -/
private theorem sum_mul_log_le {R : ℝ} {w : ℝ → ℝ} (S : Finset ℝ) (hne : S.Nonempty)
    (hpos : ∀ u ∈ S, 0 < u) (hw : ∀ u ∈ S, 0 < w u)
    (hrev : ∀ u ∈ S, u * ∑ x ∈ S with u ≤ x, w x ≤ R) {k : ℕ} (hcard : #S ≤ k + 1) :
    ∑ u ∈ S, w u * log u ≤ (∑ u ∈ S, w u) * (log (R / ∑ u ∈ S, w u) + logGap k) :=
  sum_mul_le_of_backward (f := log) (B := fun k M ↦ M * (log (R / M) + logGap k)) (R := R)
    (fun _ _ _ hu hc huc ↦ mul_log_le_base hu hc huc)
    (fun _ _ _ _ hu hc hM huT ↦ mul_log_add_le_step hu hc hM huT) S hne hpos hw hrev hcard

private theorem unique_of_sum_log {R : ℝ} {w : ℝ → ℝ} (S : Finset ℝ) (hne : S.Nonempty)
    (hpos : ∀ u ∈ S, 0 < u) (hw : ∀ u ∈ S, 0 < w u)
    (hrev : ∀ u ∈ S, u * ∑ x ∈ S with u ≤ x, w x ≤ R) {k : ℕ} (hcard : #S ≤ k + 1)
    {T : ℝ} (hT : ∑ u ∈ S, w u = T)
    (heq : T * (log (R / T) + logGap k) ≤ ∑ u ∈ S, w u * log u) :
    S = univ.image (fun i ↦ R / T * levelValue logRatio k i) ∧
      ∀ i, w (R / T * levelValue logRatio k i) = T * levelMass logRatio k i := by
  induction S using Finset.induction_on_min generalizing k T with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | insert u s hu ih =>
    have hus : u ∉ s := fun h ↦ lt_irrefl u (hu u h)
    have hfilter : {x ∈ insert u s | u ≤ x} = insert u s :=
      Finset.filter_true_of_mem fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx
        exacts [le_rfl, (hu x hx).le]
    have hu0 := hpos u (Finset.mem_insert_self u s)
    have hc0 := hw u (Finset.mem_insert_self u s)
    have hprice := hrev u (Finset.mem_insert_self u s)
    rw [hfilter, Finset.sum_insert hus] at hprice
    rw [Finset.sum_insert hus] at hT heq
    rcases s.eq_empty_or_nonempty with hs | hs
    · subst hs
      simp only [Finset.sum_empty, add_zero] at hprice hT heq
      subst hT
      have hle : u ≤ R / w u := (le_div_iff₀ hc0).mpr hprice
      have hlog := le_of_mul_le_mul_left heq hc0
      have hlogle := log_le_log hu0 hle
      have hk : k = 0 := by
        rcases Nat.eq_zero_or_pos k with hk | hk
        · exact hk
        · have := logGap_strictMono hk
          rw [logGap_zero] at this
          linarith
      subst hk
      have hu' : R / w u = u := by
        refine le_antisymm (not_lt.mp fun hlt ↦ ?_) hle
        have := log_lt_log hu0 hlt
        rw [logGap_zero] at hlog
        linarith
      rw [hu']
      constructor
      · ext y
        simp [eq_comm]
      · intro i
        simp
    · rw [Finset.card_insert_of_notMem hus] at hcard
      have hspos := hs.card_pos
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hM : 0 < ∑ x ∈ s, w x :=
        Finset.sum_pos (fun x hx ↦ hw x (Finset.mem_insert_of_mem hx)) hs
      have hrevs : ∀ x ∈ s, x * ∑ y ∈ s with x ≤ y, w y ≤ R := fun x hx ↦ by
        have h := hrev x (Finset.mem_insert_of_mem hx)
        rwa [Finset.filter_insert, ite_eq_right (not_le.mpr (hu x hx))] at h
      have hrec := sum_mul_log_le s hs (fun x hx ↦ hpos x (Finset.mem_insert_of_mem hx))
        (fun x hx ↦ hw x (Finset.mem_insert_of_mem hx)) hrevs (show #s ≤ j + 1 by omega)
      rw [← hT] at heq
      obtain ⟨huR, hratio, heq'⟩ := eq_of_step hu0 hc0 hM hprice hrec heq
      obtain ⟨hset, hmass⟩ := ih hs (fun x hx ↦ hpos x (Finset.mem_insert_of_mem hx))
        (fun x hx ↦ hw x (Finset.mem_insert_of_mem hx)) hrevs (show #s ≤ j + 1 by omega) rfl heq'
      rw [hT] at huR hratio
      set M := ∑ x ∈ s, w x
      have hx0 : 0 < logRatio j := zero_lt_one.trans (one_lt_logRatio j)
      have hscale : R / M = R / T * logRatio j := by
        rw [hratio]
        field_simp
      have hlevel : ∀ i, R / T * levelValue logRatio (j + 1) (Fin.succ i) =
          R / M * levelValue logRatio j i := fun i ↦ by
        rw [levelValue_succ, hscale, mul_assoc]
      constructor
      · ext y
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
        rw [Fin.exists_fin_succ, levelValue_zero, mul_one]
        simp only [hlevel]
        rw [← huR, hset]
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact or_congr_left eq_comm
      · intro i
        induction i using Fin.cases with
        | zero =>
          rw [levelValue_zero, mul_one, ← huR, levelMass_zero]
          have : T * (logRatio j)⁻¹ = M := by
            rw [hratio]
            field_simp
          linarith
        | succ i =>
          rw [hlevel, hmass, levelMass_succ, hratio]
          field_simp

private theorem unique_of_expect_log (d : FinDist α) (v : α → ℝ)
    (hv : ∀ a ∈ d.support, 0 < v a) {R : ℝ}
    (hrev : ∀ a ∈ d.support, postedRevenue d v (v a) ≤ R)
    {k : ℕ} (hcard : #(d.support.image v) ≤ k + 1)
    (heq : d.expect (fun a ↦ log (v a)) = log R + logGap k) :
    d.support.image v = univ.image (fun i ↦ R / 1 * levelValue logRatio k i) ∧
      ∀ i, valueMass d v (R / 1 * levelValue logRatio k i) = 1 * levelMass logRatio k i := by
  refine unique_of_sum_log _ (support_image_nonempty d v) (fun u hu ↦ ?_)
    (fun u hu ↦ valueMass_pos d v hu) (fun u hu ↦ ?_) hcard (sum_valueMass d v) ?_
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
    exact hv a ha
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
    rw [← postedRevenue_eq_sum_valueMass]
    exact hrev a ha
  · rw [← expect_eq_sum_valueMass, heq, one_mul, div_one]

/-- **Uniqueness, values.** A buyer attaining the exact gap for `k + 1` levels realizes exactly the
values of the extremal equal-revenue distribution, scaled by revenue. -/
theorem support_eq_of_expect_log_eq (d : FinDist α) (v : α → ℝ)
    (hv : ∀ a ∈ d.support, 0 < v a) {R : ℝ}
    (hrev : ∀ a ∈ d.support, postedRevenue d v (v a) ≤ R)
    {k : ℕ} (hcard : #(d.support.image v) ≤ k + 1)
    (heq : d.expect (fun a ↦ log (v a)) = log R + logGap k) :
    d.support.image v = univ.image fun i ↦ R * levelValue logRatio k i := by
  simpa using (unique_of_expect_log d v hv hrev hcard heq).1

/-- **Uniqueness, probabilities.** A buyer attaining the exact gap for `k + 1` levels realizes each
value with the probability that the extremal equal-revenue distribution gives it. -/
theorem valueMass_eq_of_expect_log_eq (d : FinDist α) (v : α → ℝ)
    (hv : ∀ a ∈ d.support, 0 < v a) {R : ℝ}
    (hrev : ∀ a ∈ d.support, postedRevenue d v (v a) ≤ R)
    {k : ℕ} (hcard : #(d.support.image v) ≤ k + 1)
    (heq : d.expect (fun a ↦ log (v a)) = log R + logGap k) (i : Fin (k + 1)) :
    valueMass d v (R * levelValue logRatio k i) = levelMass logRatio k i := by
  simpa using (unique_of_expect_log d v hv hrev hcard heq).2 i

/-- With at most `k` values the bound for `k + 1` values is not attained. -/
theorem expect_log_lt_of_card_le (d : FinDist α) (v : α → ℝ) (hv : ∀ a ∈ d.support, 0 < v a)
    {R : ℝ} (hrev : ∀ a ∈ d.support, postedRevenue d v (v a) ≤ R)
    {k : ℕ} (hcard : #(d.support.image v) ≤ k) :
    d.expect (fun a ↦ log (v a)) < log R + logGap k := by
  have hpos := (support_image_nonempty d v).card_pos
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  linarith [expect_log_le d v hv hrev hcard, logGap_strictMono (Nat.lt_succ_self j)]

end MathEconLib.PriceLevels
