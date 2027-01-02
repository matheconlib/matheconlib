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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Cost certificates for steady-state material balances

Each column gives signed net outputs per unit of an activity. Each row records
one required net delivery, zero for an internal material at steady state.
Activities have constant unit costs and independent upper bounds. The model
takes the process coefficients as data. It does not certify their physical validity.
-/

@[expose] public section

namespace MathEconLibExamples.MaterialBalance

open MathEconLib MathEconLib.Preferences

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Nonnegative activity levels that meet each balance and capacity. -/
def feasible (A : I → J → ℝ) (d : I → ℝ) (u : J → ℝ) : Set (J → ℝ) :=
  {x | (∀ j, x j ∈ Set.Icc 0 (u j)) ∧ ∀ i, ∑ j, A i j * x j = d i}

/-- Total operating cost, allowing credits as negative costs. -/
noncomputable def cost (c x : J → ℝ) : ℝ := ∑ j, c j * x j

/-- Unit cost after crediting the value of net outputs at material prices. -/
noncomputable def reduced (A : I → J → ℝ) (c : J → ℝ) (p : I → ℝ) (j : J) : ℝ :=
  c j - ∑ i, p i * A i j

/-- Expensive activities are idle and strictly profitable ones run at capacity. -/
def Supports (A : I → J → ℝ) (u c : J → ℝ) (p : I → ℝ) (x : J → ℝ) : Prop :=
  ∀ j, (0 < reduced A c p j → x j = 0) ∧ (reduced A c p j < 0 → x j = u j)

variable {A : I → J → ℝ} {d : I → ℝ} {u c x y : J → ℝ} {p : I → ℝ}

/-- Internal transfers cancel. Only net deliveries carry material value. -/
theorem accounting (c : J → ℝ) (p : I → ℝ) (hx : x ∈ feasible A d u) :
    cost c x - ∑ i, p i * d i = ∑ j, reduced A c p j * x j := by
  simp only [cost, reduced, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun j i ↦ p i * A i j * x j)]
  simp_rw [mul_assoc, ← Finset.mul_sum, hx.2]

/-- Repricing the required deliveries gives an exact cost comparison across orders. -/
theorem gap {e : I → ℝ} (c : J → ℝ) (p : I → ℝ)
    (hx : x ∈ feasible A d u) (hy : y ∈ feasible A e u) :
    cost c y - cost c x - ∑ i, p i * (e i - d i) =
      ∑ j, reduced A c p j * (y j - x j) := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [← accounting c p hy, ← accounting c p hx]
  ring

private theorem unit_gap {e : I → ℝ} (hs : Supports A u c p x)
    (hy : y ∈ feasible A e u) (j : J) : 0 ≤ reduced A c p j * (y j - x j) := by
  rcases lt_trichotomy (reduced A c p j) 0 with h | h | h
  · rw [(hs j).2 h]
    exact mul_nonneg_of_nonpos_of_nonpos h.le (sub_nonpos.mpr (hy.1 j).2)
  · simp [h]
  · rw [(hs j).1 h, sub_zero]
    exact mul_nonneg h.le (hy.1 j).1

/-- A supported schedule bounds the cost of changing the delivery order. -/
theorem delivery_bound {e : I → ℝ} (hx : x ∈ feasible A d u) (hs : Supports A u c p x)
    (hy : y ∈ feasible A e u) :
    ∑ i, p i * (e i - d i) ≤ cost c y - cost c x := by
  rw [← sub_nonneg, gap c p hx hy]
  exact Finset.sum_nonneg fun j _ ↦ unit_gap hs hy j

/-- Given one supported plan, the same prices identify all cost minimizers. -/
theorem mem_maximizers_iff (hx : x ∈ feasible A d u) (hs : Supports A u c p x) :
    y ∈ Choice.maximizers (Preference.ofUtility fun z ↦ -cost c z) (feasible A d u) ↔
      y ∈ feasible A d u ∧ Supports A u c p y := by
  rw [Choice.mem_maximizers_ofUtility]
  constructor
  · rintro ⟨hy, best⟩
    have hz : ∑ j, reduced A c p j * (y j - x j) = 0 := by
      refine le_antisymm ?_ (Finset.sum_nonneg fun j _ ↦ unit_gap hs hy j)
      rw [← gap c p hx hy]
      simpa using sub_nonpos.mpr (neg_le_neg_iff.mp (best hx))
    refine ⟨hy, fun j ↦ ?_⟩
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ unit_gap hs hy k)).mp hz j
      (Finset.mem_univ j)
    constructor
    · intro h
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hj).resolve_left h.ne')).trans ((hs j).1 h)
    · intro h
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hj).resolve_left h.ne)).trans ((hs j).2 h)
  · rintro ⟨hy, hs'⟩
    refine ⟨hy, fun z hz ↦ neg_le_neg (sub_nonneg.mp ?_)⟩
    simpa using delivery_bound hy hs' hz

/-- Supporting prices are monotone in the vector sense across orders. -/
theorem price_mono {e : I → ℝ} {q : I → ℝ} (hx : x ∈ feasible A d u)
    (hs : Supports A u c p x) (hy : y ∈ feasible A e u) (ht : Supports A u c q y) :
    0 ≤ ∑ i, (q i - p i) * (e i - d i) := by
  have h := delivery_bound hx hs hy
  have k := delivery_bound hy ht hx
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib] at h k ⊢
  linarith

/-- Two units of cheap feed and one of dear feed minimize cost for an order of three. -/
example : (fun j : Bool ↦ if j then (2 : ℝ) else 1) ∈
    Choice.maximizers (Preference.ofUtility fun z ↦
      -cost (fun j ↦ if j then 2 else 5) z)
      (feasible (fun (_ : Unit) (_ : Bool) ↦ 1) (fun _ ↦ 3) (fun _ ↦ 2)) := by
  apply (mem_maximizers_iff (x := fun j ↦ if j then 2 else 1) (p := fun _ ↦ 5) ?_ ?_).mpr
  all_goals norm_num [feasible, Supports, reduced, Set.mem_Icc, Bool.forall_bool]

end MathEconLibExamples.MaterialBalance
