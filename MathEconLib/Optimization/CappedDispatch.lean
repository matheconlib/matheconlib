/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Filter.Extr
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Dispatch of a divisible input across capped activities

A plant allocates a homogeneous feedstock. Quantities and line capacities are in input units.
The constant margin per unit includes yield times output price less variable processing cost.
The model excludes startup costs, joint constraints and changes in yield with throughput.

For a fixed total, a profitable exchange exists whenever an unfilled activity pays more than
a used one. Separating these two finite sets of margins gives a common supporting price.
For optional use, a zero-margin outlet absorbs leftover stock. Its spare capacity enforces
a nonnegative price. Tied activities may split the input arbitrarily within their bounds.

See the shared dispatch proposal in MathEconLib issue #1122.
-/

@[expose] public noncomputable section

namespace MathEconLib.CappedDispatch

variable {ι : Type*} [Fintype ι]

/-- Fixed input requirement with activity-specific upper bounds. -/
def fixed (c : ι → ℝ) (s : ℝ) : Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ c i) ∧ ∑ i, x i = s}

/-- Available stock may be left unused at zero salvage value. -/
def available (c : ι → ℝ) (s : ℝ) : Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ c i) ∧ ∑ i, x i ≤ s}

/-- Operating profit at constant net margins. -/
def profit (m x : ι → ℝ) : ℝ := ∑ i, m i * x i

/-- Unfilled lines pay at most the price and used lines pay at least the price. -/
def Supports (c m x : ι → ℝ) (p : ℝ) : Prop :=
  (∀ i, x i < c i → m i ≤ p) ∧ (∀ i, 0 < x i → p ≤ m i)

variable {c m x y : ι → ℝ} {s p : ℝ}

/-- A common price bounds the gain from any change in total input at the same capacities. -/
theorem Supports.profit_le (h : Supports c m x p) (hy : ∀ i, 0 ≤ y i)
    (hc : ∀ i, y i ≤ c i) :
    profit m y - profit m x ≤ p * ((∑ i, y i) - ∑ i, x i) := by
  rw [profit, profit, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← mul_sub]
  rcases le_or_gt (y i) (x i) with hi | hi
  · rcases hi.eq_or_lt with he | he
    · simp [he]
    exact mul_le_mul_of_nonpos_right (h.2 i ((hy i).trans_lt he)) (sub_nonpos.mpr hi)
  exact mul_le_mul_of_nonneg_right (h.1 i (hi.trans_le (hc i))) (sub_nonneg.mpr hi.le)

private theorem exchange (hx : x ∈ fixed c s) (ho : IsMaxOn (profit m) (fixed c s) x)
    (i j : ι) (hi : x i < c i) (hj : 0 < x j) : m i ≤ m j := by
  classical
  by_contra! h
  have hij : i ≠ j := by rintro rfl; exact lt_irrefl _ h
  let d := min (c i - x i) (x j)
  have hd : 0 < d := lt_min (sub_pos.mpr hi) hj
  have di : d ≤ c i - x i := min_le_left _ _
  have dj : d ≤ x j := min_le_right _ _
  let z := fun k ↦ x k + (if k = i then d else 0) - (if k = j then d else 0)
  have hb : ∀ k, 0 ≤ z k ∧ z k ≤ c k := by
    intro k
    have h₀ := hx.1 k
    have h₁ := hx.2.1 k
    by_cases hki : k = i
    · subst k
      simp [z, hij]
      constructor <;> linarith
    by_cases hkj : k = j
    · subst k
      simp [z, hki]
      constructor <;> linarith
    simpa [z, hki, hkj] using And.intro h₀ h₁
  have hz : z ∈ fixed c s := by
    refine ⟨fun k ↦ (hb k).1, fun k ↦ (hb k).2, ?_⟩
    simp [z, Finset.sum_sub_distrib, Finset.sum_add_distrib, hx.2.2]
  have he : profit m z = profit m x + m i * d - m j * d := by
    simp [profit, z, mul_sub, mul_add, mul_ite, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hle : profit m z ≤ profit m x := ho hz
  linarith [mul_lt_mul_of_pos_right h hd]

/-- All optimal fixed-total allocations, including ties and zero-capacity lines. -/
theorem fixed_iff (hx : x ∈ fixed c s) :
    IsMaxOn (profit m) (fixed c s) x ↔ ∃ p, Supports c m x p := by
  classical
  constructor
  · intro ho
    let u := Finset.univ.filter fun i ↦ x i < c i
    by_cases hu : u.Nonempty
    · obtain ⟨i, hi, hmax⟩ := u.exists_max_image m hu
      exact ⟨m i, fun k hk ↦ hmax k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩),
        fun j hj ↦ exchange hx ho i j (Finset.mem_filter.mp hi).2 hj⟩
    have hn : ∀ i, ¬ x i < c i :=
      fun i hi ↦ hu ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    rcases isEmpty_or_nonempty ι with he | he
    · exact ⟨0, fun i ↦ isEmptyElim i, fun i ↦ isEmptyElim i⟩
    obtain ⟨i, _, hmin⟩ := Finset.univ.exists_min_image m Finset.univ_nonempty
    exact ⟨m i, fun k hk ↦ (hn k hk).elim, fun k _ ↦ hmin k (Finset.mem_univ _)⟩
  · rintro ⟨p, hp⟩ y hy
    have h := hp.profit_le hy.1 hy.2.1
    rw [hx.2.2, hy.2.2, sub_self, mul_zero] at h
    exact sub_nonpos.mp h

/-- A rent certificate puts an upper bound on the gain from changing the stock. -/
theorem Supports.stock_bound {t : ℝ} (h : Supports c m x p) (hp : 0 ≤ p)
    (hs : p * (s - ∑ i, x i) = 0) (hy : y ∈ available c t) :
    profit m y - profit m x ≤ p * (t - s) := by
  refine (h.profit_le hy.1 hy.2.1).trans ?_
  rw [mul_sub] at hs
  rw [mul_sub, mul_sub, sub_eq_zero.mp hs]
  exact sub_le_sub (mul_le_mul_of_nonneg_left hy.2.2 hp) le_rfl

/-- A feasible allocation maximizes profit exactly when a nonnegative rent supports all
activities and vanishes on slack stock. No sign restriction on margins is needed. -/
theorem available_iff (hx : x ∈ available c s) :
    IsMaxOn (profit m) (available c s) x ↔
      ∃ p, Supports c m x p ∧ 0 ≤ p ∧ p * (s - ∑ i, x i) = 0 := by
  constructor
  · intro ho
    let cap : Option ι → ℝ := fun o ↦ Option.elim o (s + 1) c
    let margin : Option ι → ℝ := fun o ↦ Option.elim o 0 m
    let z : Option ι → ℝ := fun o ↦ Option.elim o (s - ∑ i, x i) x
    have hsum : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ ↦ hx.1 i
    have hroom : z none < cap none := by
      change s - ∑ i, x i < s + 1
      linarith
    have hz : z ∈ fixed cap s := by
      refine ⟨?_, ?_, ?_⟩
      · rintro (_ | i)
        · exact sub_nonneg.mpr hx.2.2
        · exact hx.1 i
      · rintro (_ | i)
        · exact hroom.le
        · exact hx.2.1 i
      rw [Fintype.sum_option]
      exact sub_add_cancel _ _
    have he (w : Option ι → ℝ) : profit margin w = profit m (fun i ↦ w (some i)) := by
      simp [profit, Fintype.sum_option, margin]
    have hopt : IsMaxOn (profit margin) (fixed cap s) z := by
      intro w hw
      change profit margin w ≤ profit margin z
      rw [he, he]
      apply ho
      refine ⟨fun i ↦ hw.1 (some i), fun i ↦ hw.2.1 (some i), ?_⟩
      have ht := hw.2.2
      rw [Fintype.sum_option] at ht
      exact (le_add_of_nonneg_left (hw.1 none)).trans ht.le
    obtain ⟨p, hp⟩ := (fixed_iff hz).mp hopt
    refine ⟨p, ⟨fun i ↦ hp.1 (some i), fun i ↦ hp.2 (some i)⟩, hp.1 none hroom, ?_⟩
    rcases hx.2.2.eq_or_lt with h | h
    · rw [h, sub_self, mul_zero]
    have hzero : p = 0 := le_antisymm (hp.2 none (sub_pos.mpr h)) (hp.1 none hroom)
    rw [hzero, zero_mul]
  · rintro ⟨p, h, hp, hs⟩ y hy
    have hle := h.stock_bound hp hs hy
    rw [sub_self, mul_zero] at hle
    exact sub_nonpos.mp hle

/-- If a line earns exactly the stock rent, routing an extra batch to that line attains
the price bound up to its remaining capacity. The resulting plan is optimal at the new stock. -/
theorem Supports.expand [DecidableEq ι] (h : Supports c m x p) (hx : x ∈ available c s)
    (hp : 0 ≤ p) (hs : p * (s - ∑ i, x i) = 0) (j : ι) (hj : m j = p)
    {d : ℝ} (hd : 0 ≤ d) (hc : x j + d ≤ c j) :
    let z := fun i ↦ x i + if i = j then d else 0
    z ∈ available c (s + d) ∧ IsMaxOn (profit m) (available c (s + d)) z ∧
      profit m z - profit m x = p * d := by
  intro z
  have he : profit m z - profit m x = p * d := by
    simp [profit, z, mul_add, mul_ite, Finset.sum_add_distrib, hj]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, he⟩
  · intro i
    apply add_nonneg (hx.1 i)
    split
    · exact hd
    · exact le_rfl
  · intro i
    by_cases hi : i = j
    · subst i
      simpa [z] using hc
    simpa [z, hi] using hx.2.1 i
  · simpa [z, Finset.sum_add_distrib] using hx.2.2
  · intro y hy
    change profit m y ≤ profit m z
    have hb := h.stock_bound hp hs hy
    rw [add_sub_cancel_left] at hb
    exact (sub_le_sub_iff_right _).mp (hb.trans_eq he.symm)

end MathEconLib.CappedDispatch
