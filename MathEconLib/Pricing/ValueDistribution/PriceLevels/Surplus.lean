/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Pricing.ValueDistribution.PriceLevels.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Best price against the full surplus of `k + 1` buyer values in a range

If the buyer's value has at most `k + 1` possible realizations, all in `[lo, hi]`, and the best
posted price earns `R`, then the full surplus is at most

`E[v] ≤ R * (1 + k * (1 - (lo / hi) ^ (1 / k)))`.

The bound is attained by the equal-revenue distribution on a geometric grid. As `k` grows, the
factor increases to `1 + log (hi / lo)`.

## Relation to the literature

These results are classical. The exact constant for a fixed number of values and its geometric
extremal distribution are the one-bidder case of Proposition 7 of Abhishek and Hajek, stated there
as the efficiency loss of a revenue-optimal auction. The proof here instead removes the lowest
value and applies the weighted arithmetic–geometric mean inequality once per level.

## Main definitions

* `surplusExcess`: `k * (1 - r ^ (1 / k))`.

## Main statements

* `expect_le_surplus`: the upper bound.
* `isGreatest_surplus`: the exact constant for `k + 1` levels in `[1, H]`.
* `surplusExcess_le_neg_log`, `tendsto_surplusExcess`: comparison with, and convergence to, the
  logarithm.

## References

* Vineet Abhishek and Bruce Hajek (2010), *Efficiency Loss in Revenue Optimal Auctions*,
  Proposition 7. [arXiv:1005.1121](https://arxiv.org/abs/1005.1121).
-/

@[expose] public section

open Filter Finset Real
open MathEconLib.Probability
open scoped Topology

namespace MathEconLib.PriceLevels

variable {α : Type*} [Fintype α]

/-- Surplus in excess of revenue, per unit of revenue, with `k` levels above the lowest one and
ratio `r` of the lowest to the highest value. -/
noncomputable def surplusExcess (k : ℕ) (r : ℝ) : ℝ := k * (1 - r ^ ((k : ℝ)⁻¹))

theorem surplusExcess_nonneg (k : ℕ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    0 ≤ surplusExcess k r :=
  mul_nonneg k.cast_nonneg (sub_nonneg.mpr (rpow_le_one h0 h1 (by positivity)))

theorem surplusExcess_anti (k : ℕ) {r s : ℝ} (h0 : 0 ≤ r) (hrs : r ≤ s) :
    surplusExcess k s ≤ surplusExcess k r :=
  mul_le_mul_of_nonneg_left (sub_le_sub_left (rpow_le_rpow h0 hrs (by positivity)) 1)
    k.cast_nonneg

/-- Adding one level: the weighted arithmetic–geometric mean inequality. -/
theorem one_sub_add_surplusExcess_le (k : ℕ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hs1 : s ≤ 1) :
    1 - r + surplusExcess k s ≤ surplusExcess (k + 1) (r * s) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [surplusExcess, Nat.cast_zero, zero_mul, add_zero, zero_add, Nat.cast_one, inv_one,
      rpow_one, one_mul]
    nlinarith
  · have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h := geom_mean_le_arith_mean2_weighted (w₁ := ((k : ℝ) + 1)⁻¹)
      (w₂ := (k : ℝ) * ((k : ℝ) + 1)⁻¹) (p₁ := r) (p₂ := s ^ ((k : ℝ)⁻¹))
      (by positivity) (by positivity) hr.le (by positivity) (by field_simp; ring)
    rw [← rpow_mul hs.le, inv_mul_cancel_left₀ hk0.ne', ← mul_rpow hr.le hs.le] at h
    have h' := mul_le_mul_of_nonneg_left h hk1.le
    have hrhs : ((k : ℝ) + 1) * (((k : ℝ) + 1)⁻¹ * r +
        (k : ℝ) * ((k : ℝ) + 1)⁻¹ * s ^ ((k : ℝ)⁻¹)) = r + k * s ^ ((k : ℝ)⁻¹) := by
      field_simp
    rw [hrhs] at h'
    simp only [surplusExcess, Nat.cast_add, Nat.cast_one]
    linarith

/-! ### The upper bound -/

private theorem sum_mul_sub_le {R hi : ℝ} {w : ℝ → ℝ} (hR : 0 ≤ R) (S : Finset ℝ)
    (hhi : ∀ u ∈ S, u ≤ hi) (hw : ∀ u ∈ S, 0 < w u)
    (hrev : ∀ u ∈ S, u * ∑ x ∈ S with u ≤ x, w x ≤ R) {k : ℕ} (hcard : #S ≤ k)
    {l : ℝ} (hl : 0 < l) (hlhi : l ≤ hi) (hlS : ∀ u ∈ S, l ≤ u) :
    ∑ u ∈ S, w u * (u - l) ≤ R * surplusExcess k (l / hi) := by
  have hhi0 : 0 < hi := hl.trans_le hlhi
  induction S using Finset.induction_on_min generalizing k l with
  | empty =>
    rw [Finset.sum_empty]
    exact mul_nonneg hR (surplusExcess_nonneg k (by positivity) ((div_le_one hhi0).mpr hlhi))
  | insert a s ha ih =>
    have has : a ∉ s := fun h ↦ lt_irrefl a (ha a h)
    have hfilter : {x ∈ insert a s | a ≤ x} = insert a s :=
      Finset.filter_true_of_mem fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx
        exacts [le_rfl, (ha x hx).le]
    have hla := hlS a (Finset.mem_insert_self a s)
    have hahi := hhi a (Finset.mem_insert_self a s)
    have ha0 : 0 < a := hl.trans_le hla
    have hprice := hrev a (Finset.mem_insert_self a s)
    rw [hfilter] at hprice
    rw [Finset.card_insert_of_notMem has] at hcard
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hrec : ∑ u ∈ s, w u * (u - a) ≤ R * surplusExcess j (a / hi) := by
      refine ih (fun x hx ↦ hhi x (Finset.mem_insert_of_mem hx))
        (fun x hx ↦ hw x (Finset.mem_insert_of_mem hx)) (fun x hx ↦ ?_) (by omega) ha0 hahi
        fun x hx ↦ (ha x hx).le
      have h := hrev x (Finset.mem_insert_of_mem hx)
      rwa [Finset.filter_insert, ite_eq_right (not_le.mpr (ha x hx))] at h
    have hsplit : ∑ u ∈ insert a s, w u * (u - l) =
        (1 - l / a) * (a * ∑ u ∈ insert a s, w u) + ∑ u ∈ s, w u * (u - a) := by
      have h1 : ∑ u ∈ insert a s, w u * (u - a) = ∑ u ∈ s, w u * (u - a) := by
        rw [Finset.sum_insert has, sub_self, mul_zero, zero_add]
      rw [← h1, ← mul_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      field_simp
      ring
    have hstep := one_sub_add_surplusExcess_le j (div_pos hl ha0) (div_pos ha0 hhi0)
      ((div_le_one hhi0).mpr hahi)
    rw [div_mul_div_cancel₀ ha0.ne'] at hstep
    have hla' : 0 ≤ 1 - l / a := sub_nonneg.mpr ((div_le_one ha0).mpr hla)
    calc ∑ u ∈ insert a s, w u * (u - l)
        ≤ (1 - l / a) * R + R * surplusExcess j (a / hi) := by
          rw [hsplit]
          exact add_le_add (mul_le_mul_of_nonneg_left hprice hla') hrec
      _ = R * (1 - l / a + surplusExcess j (a / hi)) := by ring
      _ ≤ R * surplusExcess (j + 1) (l / hi) := mul_le_mul_of_nonneg_left hstep hR

private theorem sum_mul_le_surplus {R lo hi : ℝ} {w : ℝ → ℝ} (hlo : 0 < lo) (S : Finset ℝ)
    (hne : S.Nonempty) (hloS : ∀ u ∈ S, lo ≤ u) (hhi : ∀ u ∈ S, u ≤ hi) (hw : ∀ u ∈ S, 0 < w u)
    (hrev : ∀ u ∈ S, u * ∑ x ∈ S with u ≤ x, w x ≤ R) {k : ℕ} (hcard : #S ≤ k + 1) :
    ∑ u ∈ S, w u * u ≤ R * (1 + surplusExcess k (lo / hi)) := by
  induction S using Finset.induction_on_min with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | insert a s ha _ =>
    have has : a ∉ s := fun h ↦ lt_irrefl a (ha a h)
    have hfilter : {x ∈ insert a s | a ≤ x} = insert a s :=
      Finset.filter_true_of_mem fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx
        exacts [le_rfl, (ha x hx).le]
    have hla := hloS a (Finset.mem_insert_self a s)
    have hahi := hhi a (Finset.mem_insert_self a s)
    have ha0 : 0 < a := hlo.trans_le hla
    have hhi0 : 0 < hi := ha0.trans_le hahi
    have hprice := hrev a (Finset.mem_insert_self a s)
    rw [hfilter] at hprice
    have hR : 0 ≤ R := by
      refine le_trans (mul_nonneg ha0.le (Finset.sum_nonneg fun x hx ↦ (hw x hx).le)) hprice
    rw [Finset.card_insert_of_notMem has] at hcard
    have hrec := sum_mul_sub_le hR s (fun x hx ↦ hhi x (Finset.mem_insert_of_mem hx))
      (fun x hx ↦ hw x (Finset.mem_insert_of_mem hx)) (fun x hx ↦ by
        have h := hrev x (Finset.mem_insert_of_mem hx)
        rwa [Finset.filter_insert, ite_eq_right (not_le.mpr (ha x hx))] at h)
      (show #s ≤ k by omega) ha0 hahi (fun x hx ↦ (ha x hx).le)
    have hsplit : ∑ u ∈ insert a s, w u * u =
        a * ∑ u ∈ insert a s, w u + ∑ u ∈ s, w u * (u - a) := by
      have h1 : ∑ u ∈ insert a s, w u * (u - a) = ∑ u ∈ s, w u * (u - a) := by
        rw [Finset.sum_insert has, sub_self, mul_zero, zero_add]
      rw [← h1, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ by ring
    have hanti := surplusExcess_anti k (div_pos hlo hhi0).le
      (div_le_div_of_nonneg_right hla hhi0.le)
    rw [hsplit, mul_add, mul_one]
    exact add_le_add hprice (hrec.trans (mul_le_mul_of_nonneg_left hanti hR))

/-- With at most `k + 1` values in `[lo, hi]`, none of which earns more than `R` as a price, the
full surplus is at most `R * (1 + k * (1 - (lo / hi) ^ (1 / k)))`. -/
theorem expect_le_surplus (d : FinDist α) (v : α → ℝ) {lo hi R : ℝ} (hlo : 0 < lo)
    (hv : ∀ a ∈ d.support, v a ∈ Set.Icc lo hi)
    (hrev : ∀ a ∈ d.support, postedRevenue d v (v a) ≤ R)
    {k : ℕ} (hcard : #(d.support.image v) ≤ k + 1) :
    d.expect v ≤ R * (1 + surplusExcess k (lo / hi)) := by
  have hmem : ∀ u ∈ d.support.image v, u ∈ Set.Icc lo hi := fun u hu ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
    exact hv a ha
  refine (expect_eq_sum_valueMass d v fun u ↦ u).trans_le ?_
  refine sum_mul_le_surplus hlo _ (support_image_nonempty d v) (fun u hu ↦ (hmem u hu).1)
    (fun u hu ↦ (hmem u hu).2) (fun u hu ↦ valueMass_pos d v hu) (fun u hu ↦ ?_) hcard
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
  rw [← postedRevenue_eq_sum_valueMass]
  exact hrev a ha

/-! ### The bound is attained on a geometric grid -/

/-- With a constant ratio, the levels form a geometric grid. -/
theorem levelValue_const (r : ℝ) (k : ℕ) (i : Fin (k + 1)) :
    levelValue (fun _ ↦ r) k i = r ^ (i : ℕ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine Fin.cases (by simp) (fun i ↦ ?_) i
    rw [levelValue_succ, ih i, Fin.val_succ, pow_succ']

/-- Full surplus of the equal-revenue distribution on a geometric grid. -/
theorem expect_levelDist_const {r : ℝ} (hr : 1 < r) (k : ℕ) :
    (levelDist (fun _ ↦ r) (fun _ ↦ hr) k).expect (levelValue (fun _ ↦ r) k) =
      1 + k * (1 - r⁻¹) := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans hr).ne'
  induction k with
  | zero =>
    rw [expect_levelDist_zero (fun _ ↦ hr) fun u ↦ u]
    simp
  | succ k ih =>
    have hsmul : (fun i ↦ r * levelValue (fun _ ↦ r) k i) = r • levelValue (fun _ ↦ r) k := rfl
    rw [expect_levelDist_succ (fun _ ↦ hr) k fun u ↦ u, hsmul, FinDist.expect_smul, ih,
      smul_eq_mul, inv_mul_cancel_left₀ hr0]
    push_cast
    ring

/-- **Exact constant for the full surplus** (Abhishek and Hajek). Among buyers with `k + 1` values
in `[1, H]` against whom no price earns more than `1`, the largest full surplus is
`1 + k * (1 - H ^ (-1 / k))`. -/
theorem isGreatest_surplus {H : ℝ} (hH : 1 < H) {k : ℕ} (hk : k ≠ 0) :
    IsGreatest {g : ℝ | ∃ (d : FinDist (Fin (k + 1))) (v : Fin (k + 1) → ℝ),
      (∀ i, v i ∈ Set.Icc 1 H) ∧ (∀ p, postedRevenue d v p ≤ 1) ∧ d.expect v = g}
      (1 + surplusExcess k H⁻¹) := by
  have hH0 : 0 < H := zero_lt_one.trans hH
  constructor
  · set r := H ^ ((k : ℝ)⁻¹) with hrdef
    have hr : 1 < r := one_lt_rpow hH (inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)))
    have hrk : r ^ k = H := rpow_inv_natCast_pow hH0.le hk
    refine ⟨levelDist (fun _ ↦ r) (fun _ ↦ hr) k, levelValue (fun _ ↦ r) k, fun i ↦
      ⟨one_le_levelValue (fun _ ↦ hr) k i, ?_⟩,
      postedRevenue_levelDist_le_one (fun _ ↦ hr) k, ?_⟩
    · rw [levelValue_const, ← hrk]
      exact pow_le_pow_right₀ hr.le (Nat.lt_succ_iff.mp i.isLt)
    · rw [expect_levelDist_const hr, surplusExcess, inv_rpow hH0.le]
  · rintro g ⟨d, v, hv, hrev, rfl⟩
    have hcard : #(d.support.image v) ≤ k + 1 :=
      Finset.card_image_le.trans ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))
    simpa using expect_le_surplus d v one_pos (fun i _ ↦ hv i) (fun i _ ↦ hrev (v i)) hcard

/-! ### Comparison with the logarithm -/

/-- For every number of levels the excess is at most `log (hi / lo)`. -/
theorem surplusExcess_le_neg_log (k : ℕ) {r : ℝ} (h0 : 0 < r) (h1 : r ≤ 1) :
    surplusExcess k r ≤ -log r := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa [surplusExcess] using log_nonpos h0.le h1
  · have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have h := add_one_le_exp (log r * (k : ℝ)⁻¹)
    rw [← rpow_def_of_pos h0] at h
    have h' := mul_le_mul_of_nonneg_left h hk0.le
    have : (k : ℝ) * (log r * (k : ℝ)⁻¹ + 1) = log r + k := by field_simp
    rw [surplusExcess]
    linarith

/-- As the number of levels grows, the excess tends to `log (hi / lo)`. -/
theorem tendsto_surplusExcess {r : ℝ} (h0 : 0 < r) (h1 : r ≤ 1) :
    Tendsto (fun k ↦ surplusExcess k r) atTop (𝓝 (-log r)) := by
  set t := -log r with ht
  have ht0 : 0 ≤ t := neg_nonneg.mpr (log_nonpos h0.le h1)
  have hlower : Tendsto (fun k : ℕ ↦ t / (1 + t * (k : ℝ)⁻¹)) atTop (𝓝 t) := by
    have h := ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul t).const_add 1
    have h' : Tendsto (fun k : ℕ ↦ t / (1 + t * (k : ℝ)⁻¹)) atTop (𝓝 (t / (1 + t * 0))) :=
      tendsto_const_nhds.div h (by simp)
    rwa [mul_zero, add_zero, div_one] at h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_
    (Eventually.of_forall fun k ↦ surplusExcess_le_neg_log k h0 h1)
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hpos : 0 < 1 + t * (k : ℝ)⁻¹ := by positivity
  have hexp : r ^ ((k : ℝ)⁻¹) ≤ (1 + t * (k : ℝ)⁻¹)⁻¹ := by
    have h := add_one_le_exp (t * (k : ℝ)⁻¹)
    rw [rpow_def_of_pos h0, show log r * (k : ℝ)⁻¹ = -(t * (k : ℝ)⁻¹) by rw [ht]; ring, exp_neg]
    exact inv_anti₀ hpos (by linarith)
  calc t / (1 + t * (k : ℝ)⁻¹) = k * (1 - (1 + t * (k : ℝ)⁻¹)⁻¹) := by
        field_simp
        ring
    _ ≤ surplusExcess k r := mul_le_mul_of_nonneg_left (by linarith) hk0.le

end MathEconLib.PriceLevels
