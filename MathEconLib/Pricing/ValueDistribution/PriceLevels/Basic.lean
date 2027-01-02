/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Posted prices against finitely many buyer values

A buyer's value takes finitely many values. A seller posting the price `p` earns
`p * P(value ≥ p)`, which is `postedRevenue`. This file has the two tools used to compare the best
posted-price revenue with other moments of the value.

* **Upper bounds.** `expect_le_of_backward` turns a one-step inequality into a bound for every
  distribution with at most `k + 1` values. The step removes the lowest value.
* **Extremal distributions.** Given ratios `x 0, x 1, … > 1`, the distribution `levelDist` on
  `k + 1` values is built by the same recursion run backwards: scale the previous distribution up
  by `x k`, shrink its mass by the same factor, and put the freed mass on the value `1`. Every one
  of its values, used as a price, earns exactly `1`, and no price earns more.

The distributions with constant revenue are the discrete equal-revenue distributions, a standard
source of worst cases in monopoly pricing.

## Main definitions

* `postedRevenue`: revenue from a posted price.
* `valueMass`: the probability of each realized value.
* `levelValue`, `levelMass`, `levelDist`: the equal-revenue distribution with given ratios.

## Main statements

* `expect_le_of_backward`: a one-step inequality bounds an expectation at every number of levels.
* `postedRevenue_levelDist_le_one`: no price earns more than `1` against `levelDist`.
* `postedRevenue_levelDist_levelValue`: each of its values earns exactly `1`.
* `expect_levelDist_succ`: the recursion for expectations under `levelDist`.
-/

@[expose] public section

open Finset
open MathEconLib.Probability

namespace MathEconLib.PriceLevels

variable {α : Type*} [Fintype α]

/-- Revenue from posting the price `p` to a buyer with value `v a` with probability `d.pmf a`. The
buyer buys when indifferent. -/
noncomputable def postedRevenue (d : FinDist α) (v : α → ℝ) (p : ℝ) : ℝ :=
  p * ∑ a with p ≤ v a, d.pmf a

/-! ### Upper bounds by removing the lowest value -/

/-- Backward induction on the set of values, for unnormalized masses. Here `B k M` bounds the
total of `w * f` over at most `k + 1` values with mass `M`. -/
theorem sum_mul_le_of_backward {f : ℝ → ℝ} {B : ℕ → ℝ → ℝ} {R : ℝ} {w : ℝ → ℝ}
    (base : ∀ k u c, 0 < u → 0 < c → u * c ≤ R → c * f u ≤ B k c)
    (step : ∀ k u c M, 0 < u → 0 < c → 0 < M → u * (c + M) ≤ R →
      c * f u + B k M ≤ B (k + 1) (c + M))
    (S : Finset ℝ) (hne : S.Nonempty) (hpos : ∀ u ∈ S, 0 < u) (hw : ∀ u ∈ S, 0 < w u)
    (hrev : ∀ u ∈ S, u * ∑ x ∈ S with u ≤ x, w x ≤ R) {k : ℕ} (hcard : #S ≤ k + 1) :
    ∑ u ∈ S, w u * f u ≤ B k (∑ u ∈ S, w u) := by
  induction S using Finset.induction_on_min generalizing k with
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
    rw [Finset.sum_insert hus, Finset.sum_insert hus]
    rcases s.eq_empty_or_nonempty with hs | hs
    · subst hs
      simp only [Finset.sum_empty, add_zero] at hprice ⊢
      exact base k u (w u) hu0 hc0 hprice
    · rw [Finset.card_insert_of_notMem hus] at hcard
      have hspos := hs.card_pos
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hM : 0 < ∑ x ∈ s, w x :=
        Finset.sum_pos (fun x hx ↦ hw x (Finset.mem_insert_of_mem hx)) hs
      have hrec : ∑ x ∈ s, w x * f x ≤ B j (∑ x ∈ s, w x) := by
        refine ih hs (fun x hx ↦ hpos x (Finset.mem_insert_of_mem hx))
          (fun x hx ↦ hw x (Finset.mem_insert_of_mem hx)) (fun x hx ↦ ?_) (by omega)
        have h := hrev x (Finset.mem_insert_of_mem hx)
        rwa [Finset.filter_insert, ite_eq_right (not_le.mpr (hu x hx))] at h
      linarith [step j u (w u) _ hu0 hc0 hM hprice]

/-- Probability that the buyer's value equals `u`. -/
noncomputable def valueMass (d : FinDist α) (v : α → ℝ) (u : ℝ) : ℝ :=
  ∑ a ∈ d.support with v a = u, d.pmf a

theorem valueMass_pos (d : FinDist α) (v : α → ℝ) {u : ℝ} (hu : u ∈ d.support.image v) :
    0 < valueMass d v u := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
  exact Finset.sum_pos (fun b hb ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2)
    ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩

theorem sum_valueMass (d : FinDist α) (v : α → ℝ) :
    ∑ u ∈ d.support.image v, valueMass d v u = 1 := by
  simp only [valueMass]
  rw [Finset.sum_fiberwise_of_maps_to fun a ha ↦ Finset.mem_image_of_mem v ha, d.sum_support_pmf]

theorem support_image_nonempty (d : FinDist α) (v : α → ℝ) : (d.support.image v).Nonempty := by
  obtain ⟨a, ha⟩ := d.exists_pmf_pos
  exact ⟨v a, Finset.mem_image_of_mem v (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)⟩

/-- Expectations of functions of the value are sums over the realized values. -/
theorem expect_eq_sum_valueMass (d : FinDist α) (v : α → ℝ) (f : ℝ → ℝ) :
    d.expect (fun a ↦ f (v a)) = ∑ u ∈ d.support.image v, valueMass d v u * f u := by
  rw [d.expect_eq_sum_support,
    ← Finset.sum_fiberwise_of_maps_to fun a ha ↦ Finset.mem_image_of_mem v ha]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [valueMass, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [(Finset.mem_filter.mp ha).2, smul_eq_mul]

/-- Posted revenue in terms of the masses of the realized values. -/
theorem postedRevenue_eq_sum_valueMass (d : FinDist α) (v : α → ℝ) (p : ℝ) :
    postedRevenue d v p = p * ∑ u ∈ d.support.image v with p ≤ u, valueMass d v u := by
  have hsupp : ∑ a with p ≤ v a, d.pmf a = ∑ a ∈ d.support with p ≤ v a, d.pmf a := by
    refine (Finset.sum_subset (Finset.filter_subset_filter _ (Finset.subset_univ _))
      fun a ha hna ↦ ?_).symm
    refine le_antisymm (not_lt.mp fun hpos ↦ hna ?_) (d.nonneg a)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ a, hpos⟩, (Finset.mem_filter.mp ha).2⟩
  rw [postedRevenue, hsupp, ← Finset.sum_fiberwise_of_maps_to (s := {a ∈ d.support | p ≤ v a})
    (t := {u ∈ d.support.image v | p ≤ u}) (g := v) (fun a ha ↦ by
      rw [Finset.mem_filter] at ha ⊢
      exact ⟨Finset.mem_image_of_mem v ha.1, ha.2⟩)]
  congr 1
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [valueMass]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext a
  simp only [Finset.mem_filter] at hu ⊢
  constructor
  · rintro ⟨⟨ha, -⟩, hau⟩
    exact ⟨ha, hau⟩
  · rintro ⟨ha, rfl⟩
    exact ⟨⟨ha, hu.2⟩, rfl⟩

/-- **Backward induction over price levels.** Suppose the one-value bound `base` and the one-step
inequality `step` hold. Then `B k 1` bounds the expectation of `f` for every buyer whose value has
at most `k + 1` possible realizations and against whom no realized value earns more than `R`. -/
theorem expect_le_of_backward {f : ℝ → ℝ} {B : ℕ → ℝ → ℝ} {R : ℝ}
    (base : ∀ k u c, 0 < u → 0 < c → u * c ≤ R → c * f u ≤ B k c)
    (step : ∀ k u c M, 0 < u → 0 < c → 0 < M → u * (c + M) ≤ R →
      c * f u + B k M ≤ B (k + 1) (c + M))
    (d : FinDist α) (v : α → ℝ) (hv : ∀ a ∈ d.support, 0 < v a)
    (hrev : ∀ a ∈ d.support, postedRevenue d v (v a) ≤ R)
    {k : ℕ} (hcard : #(d.support.image v) ≤ k + 1) :
    d.expect (fun a ↦ f (v a)) ≤ B k 1 := by
  rw [expect_eq_sum_valueMass, ← sum_valueMass d v]
  refine sum_mul_le_of_backward base step _ (support_image_nonempty d v) (fun u hu ↦ ?_)
    (fun u hu ↦ valueMass_pos d v hu) (fun u hu ↦ ?_) hcard
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
    exact hv a ha
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
    rw [← postedRevenue_eq_sum_valueMass]
    exact hrev a ha

/-- Some realized value is a best posted price among the realized values, and it earns a positive
amount when all realized values are positive. -/
theorem exists_best_level (d : FinDist α) (v : α → ℝ) (hv : ∀ a ∈ d.support, 0 < v a) :
    ∃ a ∈ d.support, 0 < postedRevenue d v (v a) ∧
      ∀ b ∈ d.support, postedRevenue d v (v b) ≤ postedRevenue d v (v a) := by
  obtain ⟨a₀, ha₀⟩ := d.exists_pmf_pos
  obtain ⟨a, ha, hmax⟩ := d.support.exists_max_image (fun a ↦ postedRevenue d v (v a))
    ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, ha₀⟩⟩
  refine ⟨a, ha, mul_pos (hv a ha) ?_, hmax⟩
  exact Finset.sum_pos' (fun b _ ↦ d.nonneg b)
    ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, le_rfl⟩, (Finset.mem_filter.mp ha).2⟩

/-! ### Equal-revenue distributions with prescribed ratios -/

/-- Values of the equal-revenue distribution on `k + 1` levels: the lowest value is `1`, and the
others are the previous values scaled by `x k`. -/
noncomputable def levelValue (x : ℕ → ℝ) : (k : ℕ) → Fin (k + 1) → ℝ
  | 0 => fun _ ↦ 1
  | k + 1 => Fin.cons (α := fun _ ↦ ℝ) 1 fun i ↦ x k * levelValue x k i

/-- Masses of the equal-revenue distribution on `k + 1` levels: the previous masses divided by
`x k`, with the freed mass on the lowest value. -/
noncomputable def levelMass (x : ℕ → ℝ) : (k : ℕ) → Fin (k + 1) → ℝ
  | 0 => fun _ ↦ 1
  | k + 1 => Fin.cons (α := fun _ ↦ ℝ) (1 - (x k)⁻¹) fun i ↦ (x k)⁻¹ * levelMass x k i

variable {x : ℕ → ℝ}

@[simp] theorem levelValue_level_zero (x : ℕ → ℝ) (i : Fin 1) : levelValue x 0 i = 1 := by
  rw [levelValue]

@[simp] theorem levelValue_zero (x : ℕ → ℝ) (k : ℕ) : levelValue x k 0 = 1 := by
  cases k with
  | zero => rw [levelValue]
  | succ k => rw [levelValue, Fin.cons_zero]

@[simp] theorem levelValue_succ (x : ℕ → ℝ) (k : ℕ) (i : Fin (k + 1)) :
    levelValue x (k + 1) i.succ = x k * levelValue x k i := by
  rw [levelValue, Fin.cons_succ]

@[simp] theorem levelMass_level_zero (x : ℕ → ℝ) (i : Fin 1) : levelMass x 0 i = 1 := by
  rw [levelMass]

@[simp] theorem levelMass_zero (x : ℕ → ℝ) (k : ℕ) :
    levelMass x (k + 1) 0 = 1 - (x k)⁻¹ := by
  rw [levelMass, Fin.cons_zero]

@[simp] theorem levelMass_succ (x : ℕ → ℝ) (k : ℕ) (i : Fin (k + 1)) :
    levelMass x (k + 1) i.succ = (x k)⁻¹ * levelMass x k i := by
  rw [levelMass, Fin.cons_succ]

theorem one_le_levelValue (hx : ∀ k, 1 < x k) (k : ℕ) (i : Fin (k + 1)) :
    1 ≤ levelValue x k i := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine Fin.cases (by simp) (fun i ↦ ?_) i
    rw [levelValue_succ]
    nlinarith [hx k, ih i]

theorem levelValue_pos (hx : ∀ k, 1 < x k) (k : ℕ) (i : Fin (k + 1)) : 0 < levelValue x k i :=
  zero_lt_one.trans_le (one_le_levelValue hx k i)

/-- The levels are listed in increasing order, so there are exactly `k + 1` of them. -/
theorem levelValue_strictMono (hx : ∀ k, 1 < x k) (k : ℕ) : StrictMono (levelValue x k) := by
  induction k with
  | zero => exact fun i j hij ↦ absurd hij (by omega)
  | succ k ih =>
    intro i j hij
    induction j using Fin.cases with
    | zero => exact absurd hij (Fin.not_lt_zero i)
    | succ j =>
      rw [levelValue_succ]
      induction i using Fin.cases with
      | zero =>
        rw [levelValue_zero]
        nlinarith [hx k, one_le_levelValue hx k j]
      | succ i =>
        rw [levelValue_succ]
        exact mul_lt_mul_of_pos_left (ih (Fin.succ_lt_succ_iff.mp hij))
          (zero_lt_one.trans (hx k))

theorem levelMass_pos (hx : ∀ k, 1 < x k) (k : ℕ) (i : Fin (k + 1)) : 0 < levelMass x k i := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · rw [levelMass_zero]
      exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (hx k))
    · rw [levelMass_succ]
      exact mul_pos (inv_pos.mpr (zero_lt_one.trans (hx k))) (ih i)

theorem sum_levelMass (x : ℕ → ℝ) (k : ℕ) : ∑ i, levelMass x k i = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_succ, levelMass_zero]
    simp only [levelMass_succ]
    rw [← Finset.mul_sum, ih]
    ring

/-- The equal-revenue distribution on `k + 1` levels with ratios `x`. -/
noncomputable def levelDist (x : ℕ → ℝ) (hx : ∀ k, 1 < x k) (k : ℕ) : FinDist (Fin (k + 1)) :=
  ⟨levelMass x k, fun i ↦ (levelMass_pos hx k i).le, sum_levelMass x k⟩

theorem levelDist_pmf (hx : ∀ k, 1 < x k) (k : ℕ) (i : Fin (k + 1)) :
    (levelDist x hx k).pmf i = levelMass x k i := rfl

/-- Expectations under `levelDist` satisfy the recursion that adds one level below. -/
theorem expect_levelDist_succ (hx : ∀ k, 1 < x k) (k : ℕ) (f : ℝ → ℝ) :
    (levelDist x hx (k + 1)).expect (fun i ↦ f (levelValue x (k + 1) i)) =
      (1 - (x k)⁻¹) * f 1 +
        (x k)⁻¹ * (levelDist x hx k).expect fun i ↦ f (x k * levelValue x k i) := by
  simp only [FinDist.expect_eq_sum, smul_eq_mul, levelDist_pmf]
  rw [Fin.sum_univ_succ, levelMass_zero, levelValue_zero, Finset.mul_sum]
  simp only [levelMass_succ, levelValue_succ, mul_assoc]

theorem expect_levelDist_zero (hx : ∀ k, 1 < x k) (f : ℝ → ℝ) :
    (levelDist x hx 0).expect (fun i ↦ f (levelValue x 0 i)) = f 1 := by
  simp only [FinDist.expect_eq_sum, smul_eq_mul, levelDist_pmf, levelMass_level_zero,
    levelValue_level_zero, one_mul]
  exact Fin.sum_univ_one _

private theorem mul_tail_levelMass_le_one (hx : ∀ k, 1 < x k) (k : ℕ) (p : ℝ) :
    p * ∑ i, (if p ≤ levelValue x k i then levelMass x k i else 0) ≤ 1 := by
  have hnonneg : ∀ (k : ℕ) (p : ℝ),
      0 ≤ ∑ i, (if p ≤ levelValue x k i then levelMass x k i else 0) := fun k p ↦
    Finset.sum_nonneg fun i _ ↦ by
      split_ifs
      exacts [(levelMass_pos hx k i).le, le_rfl]
  have hle : ∀ (k : ℕ) (p : ℝ),
      ∑ i, (if p ≤ levelValue x k i then levelMass x k i else 0) ≤ 1 := fun k p ↦ by
    rw [← sum_levelMass x k]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split_ifs
    exacts [le_rfl, (levelMass_pos hx k i).le]
  have hsmall : ∀ (k : ℕ) (p : ℝ), p ≤ 1 →
      p * ∑ i, (if p ≤ levelValue x k i then levelMass x k i else 0) ≤ 1 := fun k p hp ↦
    (mul_le_mul_of_nonneg_right hp (hnonneg k p)).trans ((one_mul _).trans_le (hle k p))
  induction k generalizing p with
  | zero =>
    rcases le_or_gt p 1 with hp | hp
    · exact hsmall 0 p hp
    · simp [not_le.mpr hp]
  | succ k ih =>
    rcases le_or_gt p 1 with hp | hp
    · exact hsmall (k + 1) p hp
    · have hxk : 0 < x k := zero_lt_one.trans (hx k)
      have hcond : ∀ i, p ≤ x k * levelValue x k i ↔ p / x k ≤ levelValue x k i := fun i ↦ by
        rw [div_le_iff₀ hxk, mul_comm]
      rw [Fin.sum_univ_succ]
      simp only [levelValue_zero, levelValue_succ, levelMass_succ, hcond,
        ite_eq_right (not_le.mpr hp), zero_add]
      have hsum : ∑ i, (if p / x k ≤ levelValue x k i then (x k)⁻¹ * levelMass x k i else 0) =
          (x k)⁻¹ * ∑ i, (if p / x k ≤ levelValue x k i then levelMass x k i else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> simp
      rw [hsum, ← mul_assoc, ← div_eq_mul_inv]
      exact ih (p / x k)

/-- No posted price, realized or not, earns more than `1` against `levelDist`. -/
theorem postedRevenue_levelDist_le_one (hx : ∀ k, 1 < x k) (k : ℕ) (p : ℝ) :
    postedRevenue (levelDist x hx k) (levelValue x k) p ≤ 1 := by
  rw [postedRevenue, Finset.sum_filter]
  exact mul_tail_levelMass_le_one hx k p

/-- **Equal revenue.** Every level of `levelDist`, posted as a price, earns exactly `1`. -/
theorem postedRevenue_levelDist_levelValue (hx : ∀ k, 1 < x k) (k : ℕ) (j : Fin (k + 1)) :
    postedRevenue (levelDist x hx k) (levelValue x k) (levelValue x k j) = 1 := by
  rw [postedRevenue, Finset.sum_filter]
  simp only [levelDist_pmf]
  induction k with
  | zero => simp
  | succ k ih =>
    have hxk : 0 < x k := zero_lt_one.trans (hx k)
    induction j using Fin.cases with
    | zero =>
      simp only [levelValue_zero, one_le_levelValue hx (k + 1), ite_true, sum_levelMass, mul_one]
    | succ j =>
      have hnot : ¬ x k * levelValue x k j ≤ 1 := by
        rw [not_le]
        nlinarith [hx k, one_le_levelValue hx k j]
      rw [Fin.sum_univ_succ]
      simp only [levelValue_zero, levelValue_succ, levelMass_succ, mul_le_mul_iff_right₀ hxk,
        ite_eq_right hnot, zero_add]
      have hsum : ∑ i, (if levelValue x k j ≤ levelValue x k i then
            (x k)⁻¹ * levelMass x k i else 0) =
          (x k)⁻¹ * ∑ i, (if levelValue x k j ≤ levelValue x k i then levelMass x k i else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> simp
      rw [hsum]
      calc x k * levelValue x k j *
            ((x k)⁻¹ * ∑ i, (if levelValue x k j ≤ levelValue x k i then levelMass x k i else 0))
          = (x k * (x k)⁻¹) * (levelValue x k j *
            ∑ i, (if levelValue x k j ≤ levelValue x k i then levelMass x k i else 0)) := by ring
        _ = 1 := by rw [ih j, mul_inv_cancel₀ hxk.ne', one_mul]

end MathEconLib.PriceLevels
