/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Choice.Maximizers
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import MathEconLib.Optimization.FiniteLP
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

open Optimization.FiniteLP (Balanced strong_mixed total) in
/-- A feasible order admits a feasible operating plan and signed supporting material prices. -/
theorem exists_supported_of_feasible (c : J → ℝ) (hfeas : (feasible A d u).Nonempty) :
    ∃ x ∈ feasible A d u, ∃ p, Supports A u c p x := by
  classical
  let cap : J → J → ℝ := fun j k ↦ if k = j then 1 else 0
  have cap_eval (j : J) (z : J → ℝ) : total (cap j) z = z j := by
    simp [total, cap, ite_mul]
  have balanced_iff_feasible (z : J → ℝ) : Balanced cap u A d z ↔ z ∈ feasible A d u := by
    constructor
    · intro hz
      exact ⟨fun j ↦ ⟨hz.1.1 j, by simpa [cap_eval] using hz.1.2 j⟩, hz.2⟩
    · intro hz
      exact ⟨⟨fun j ↦ (hz.1 j).1, fun j ↦ by simpa [cap_eval] using (hz.1 j).2⟩, hz.2⟩
  obtain ⟨z, hz⟩ := hfeas
  have hbound (y : J → ℝ) (hy : Balanced cap u A d y) : total (-c) y ≤ ∑ j, |c j| * u j := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hj := ((balanced_iff_feasible y).mp hy).1 j
    exact (mul_le_mul_of_nonneg_right (neg_le_abs (c j)) hj.1).trans
      (mul_le_mul_of_nonneg_left hj.2 (abs_nonneg _))
  obtain ⟨x, k, q, hx, hp, hgap⟩ := strong_mixed ((balanced_iff_feasible z).mpr hz) ⟨_, hbound⟩
  have hplan := (balanced_iff_feasible x).mp hx
  let m : I → ℝ := -q
  have hcover (j : J) : 0 ≤ reduced A c m j + k j := by
    have hj := hp.2 j
    have hcap : (∑ r, cap r j * k r) = k j := by simp [cap, ite_mul]
    rw [hcap] at hj
    change -(c j) ≤ k j + ∑ i, A i j * q i at hj
    have hm : reduced A c m j = c j + ∑ i, A i j * q i := by
      simp [m, reduced, Finset.sum_neg_distrib, mul_comm]
    rw [hm]
    linarith only [hj]
  have hbill : (∑ j, reduced A c m j * x j) + (∑ j, u j * k j) = 0 := by
    have ha := accounting c m hplan
    simp only [m, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add, cost] at ha
    simp_rw [mul_comm (q _)] at ha
    simp only [total, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] at hgap
    linarith only [ha, hgap]
  -- The activity and capacity slack terms are nonnegative and their sum is the zero gap.
  have hzero : (∑ j, (reduced A c m j + k j) * x j) +
      (∑ j, k j * (u j - x j)) = 0 := by
    simp only [add_mul, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp_rw [mul_comm (k _)]
    linarith only [hbill]
  have hcol (j : J) (_ : j ∈ Finset.univ) := mul_nonneg (hcover j) (hplan.1 j).1
  have hrow (j : J) (_ : j ∈ Finset.univ) := mul_nonneg (hp.1 j) (sub_nonneg.mpr (hplan.1 j).2)
  obtain ⟨hcolSum, hrowSum⟩ :=
    (add_eq_zero_iff_of_nonneg (Finset.sum_nonneg hcol) (Finset.sum_nonneg hrow)).mp hzero
  refine ⟨x, hplan, m, fun j ↦ ⟨?_, ?_⟩⟩
  · intro hj
    have h := (Finset.sum_eq_zero_iff_of_nonneg hcol).mp hcolSum j (Finset.mem_univ j)
    exact (mul_eq_zero.mp h).resolve_left (ne_of_gt (add_pos_of_pos_of_nonneg hj (hp.1 j)))
  · intro hj
    have h := (Finset.sum_eq_zero_iff_of_nonneg hrow).mp hrowSum j (Finset.mem_univ j)
    have hpos : 0 < k j := by linarith only [hcover j, hj]
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hpos.ne')).symm

private theorem two_feed_feasible : (fun j : Bool ↦ if j then (2 : ℝ) else 1) ∈
    feasible (fun (_ : Unit) (_ : Bool) ↦ 1) (fun _ ↦ 3) (fun _ ↦ 2) := by
  norm_num [feasible, Set.mem_Icc, Bool.forall_bool]

/-- Two units of cheap feed and one of dear feed minimize cost for an order of three. -/
example : (fun j : Bool ↦ if j then (2 : ℝ) else 1) ∈
    Choice.maximizers (Preference.ofUtility fun z ↦
      -cost (fun j ↦ if j then 2 else 5) z)
      (feasible (fun (_ : Unit) (_ : Bool) ↦ 1) (fun _ ↦ 3) (fun _ ↦ 2)) := by
  have hs : Supports (fun (_ : Unit) (_ : Bool) ↦ 1) (fun _ ↦ 2)
      (fun j ↦ if j then 2 else 5) (fun _ ↦ 5) (fun j ↦ if j then 2 else 1) := by
    norm_num [Supports, reduced, Bool.forall_bool]
  exact (mem_maximizers_iff two_feed_feasible hs).mpr ⟨two_feed_feasible, hs⟩

/-- The two-feed order admits a feasible plan with supporting material prices. -/
example : ∃ x ∈ feasible (fun (_ : Unit) (_ : Bool) ↦ 1) (fun _ ↦ 3) (fun _ ↦ 2),
    ∃ p : Unit → ℝ, Supports (fun _ _ ↦ 1) (fun _ ↦ 2) (fun j ↦ if j then 2 else 5) p x :=
  exists_supported_of_feasible _ ⟨_, two_feed_feasible⟩

end MathEconLibExamples.MaterialBalance
