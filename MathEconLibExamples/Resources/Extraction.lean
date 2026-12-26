/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Choice.Maximizers
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# When should a mine leave ore underground?

A price taker can extract a divisible stock at any finite set of dates. The margin is
discounted net revenue per unit. Leaving ore in the ground pays zero. There are no rate
limits, stock effects on cost or fixed charges. The rent is the best margin including
the outside option. The gap separates the cost of unused reserves from mistimed output.
This is a fixed-price allocation problem, with no equilibrium price dynamics.
-/

@[expose] public section

namespace MathEconLibExamples.Extraction

open MathEconLib MathEconLib.Preferences

variable {T : Type*} [Fintype T]

/-- Extraction is irreversible and bounded in total by the initial stock. -/
def feasible (stock : ℝ) : Set (T → ℝ) :=
  {q | (∀ t, 0 ≤ q t) ∧ ∑ t, q t ≤ stock}

/-- Total discounted operating profit. -/
noncomputable def profit (m q : T → ℝ) : ℝ := ∑ t, m t * q t

/-- The outside option makes the best attainable unit rent well defined even without dates. -/
theorem exists_rent {ι : Type*} [Finite ι] (m : ι → ℝ) :
    ∃ r : ℝ, 0 ≤ r ∧ (∀ t, m t ≤ r) ∧ (r = 0 ∨ ∃ t, m t = r) := by
  classical
  let := Fintype.ofFinite ι
  let s := insert (0 : ℝ) (Finset.univ.image m)
  obtain ⟨r, hr, hmax⟩ := s.exists_max_image id ⟨0, by simp [s]⟩
  exact ⟨r, hmax 0 (by simp [s]), fun t ↦ hmax (m t) (by simp [s]),
    by simpa [s] using hr⟩

/-- Exact loss against the value of reserves at rent `r`. -/
theorem profit_gap (stock r : ℝ) (m q : T → ℝ) :
    stock * r - profit m q =
      (stock - ∑ t, q t) * r + ∑ t, (r - m t) * q t := by
  simp only [profit, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- Attain the benchmark by leaving stock underground or selling all at one best date. -/
theorem exists_profit_eq {stock r : ℝ} {m : T → ℝ} (hs : 0 ≤ stock)
    (ha : r = 0 ∨ ∃ t, m t = r) :
    ∃ x ∈ feasible stock, profit m x = stock * r := by
  classical
  rcases ha with h | ⟨t, ht⟩
  · exact ⟨0, by simp [feasible, hs], by simp [profit, h]⟩
  · let x : T → ℝ := fun i ↦ if i = t then stock else 0
    exact ⟨x, by simp [feasible, x, hs, apply_ite], by simp [profit, x, mul_ite, ht, mul_comm]⟩

/-- A positive rent forces depletion. Every active date must attain the rent,
including when the rent is zero. Any division among tied dates is allowed. -/
theorem mem_maximizers_iff {stock r : ℝ} {m q : T → ℝ}
    (hr : 0 ≤ r) (hu : ∀ t, m t ≤ r) (ha : r = 0 ∨ ∃ t, m t = r) :
    q ∈ Choice.maximizers (Preference.ofUtility (profit m)) (feasible stock) ↔
      q ∈ feasible stock ∧ (0 < r → ∑ t, q t = stock) ∧ ∀ t, 0 < q t → m t = r := by
  have hn (x : T → ℝ) (hx : x ∈ feasible stock) (t : T) :
      0 ≤ (r - m t) * x t := mul_nonneg (sub_nonneg.mpr (hu t)) (hx.1 t)
  have bound (x : T → ℝ) (hx : x ∈ feasible stock) : profit m x ≤ stock * r := by
    rw [← sub_nonneg, profit_gap]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hx.2) hr)
      (Finset.sum_nonneg fun t _ ↦ hn x hx t)
  rw [Choice.mem_maximizers_ofUtility]
  constructor
  · rintro ⟨hq, hbest⟩
    have hs := (Finset.sum_nonneg fun t _ ↦ hq.1 t).trans hq.2
    have hv : stock * r ≤ profit m q := by
      obtain ⟨x, hx, he⟩ := exists_profit_eq hs ha
      rw [← he]
      exact hbest hx
    have hz := sub_nonpos.mpr hv
    rw [profit_gap] at hz
    have h₀ := mul_nonneg (sub_nonneg.mpr hq.2) hr
    have h₁ := Finset.sum_nonneg (s := Finset.univ) fun t _ ↦ hn q hq t
    refine ⟨hq, fun hp ↦ hq.2.eq_of_not_lt fun h ↦ ?_, fun t ht ↦
      (hu t).eq_of_not_lt fun h ↦ ?_⟩
    · exact (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) hp) h₁).not_ge hz
    · exact (add_pos_of_nonneg_of_pos h₀ (Finset.sum_pos' (fun i _ ↦ hn q hq i)
        ⟨t, Finset.mem_univ _, mul_pos (sub_pos.mpr h) ht⟩)).not_ge hz
  · rintro ⟨hq, hd, hm⟩
    have hz : stock * r - profit m q = 0 := by
      rw [profit_gap, Finset.sum_eq_zero (f := fun t ↦ (r - m t) * q t), add_zero]
      · rcases hr.eq_or_lt with h | h
        · rw [← h, mul_zero]
        · rw [hd h, sub_self, zero_mul]
      · intro t _
        rcases (hq.1 t).eq_or_lt with h | h
        · rw [← h, mul_zero]
        · rw [hm t h, sub_self, zero_mul]
    exact ⟨hq, fun x hx ↦ (bound x hx).trans_eq (sub_eq_zero.mp hz)⟩

/-- With two equally profitable dates, a split can be optimal. -/
example : (fun _ : Bool ↦ (3 : ℝ)) ∈ Choice.maximizers
    (Preference.ofUtility (profit fun _ ↦ 5)) (feasible 6) := by
  rw [mem_maximizers_iff (r := 5) (by norm_num) (fun _ ↦ le_rfl) (.inr ⟨true, rfl⟩)]
  norm_num [feasible]

/-- With negative margins the entire stock can optimally stay underground. -/
example : (0 : Bool → ℝ) ∈ Choice.maximizers
    (Preference.ofUtility (profit fun _ ↦ -2)) (feasible 6) := by
  rw [mem_maximizers_iff (r := 0) (by norm_num) (by intro t; norm_num) (.inl rfl)]
  norm_num [feasible]

end MathEconLibExamples.Extraction
