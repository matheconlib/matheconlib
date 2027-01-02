/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Choice.Maximizers
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fin.VecNotation

/-!
# Changeover order on shared equipment

A plant runs each product once per round. A successor permutation includes the return
changeover. It must form one tour. A cheaper collection of separate loops cannot run
as a single repeating order. Times and quantities are fixed and every transition is
allowed. Costs are additive, directional and measured per round.

Price each origin and destination and charge for leaving selected product families.
Every tour must pay for at least one exit per family, even for overlapping families.
The excess over the resulting bound separates edge slack from repeated exits.
Given one attaining tour, the same prices identify all optimal orders. We do not
assume that every instance admits attaining prices.

This uses directed cuts in the spirit of Dantzig, Fulkerson and Johnson (1954),
[Solution of a Large-Scale Traveling-Salesman Problem](https://doi.org/10.1287/opre.2.4.393).
See [design #1478](https://github.com/matheconlib/matheconlib/issues/1478).
-/

@[expose] public noncomputable section

namespace MathEconLib.ChangeoverOrder

open Preferences

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

/-- Every product can reach every other within a round. -/
def IsTour (σ : Equiv.Perm I) : Prop :=
  ∀ i j : I, ∃ n : Fin (Fintype.card I), (σ : I → I)^[n.val] i = j

/-- The bill includes one outgoing transition per product. -/
def bill (c : I → I → ℝ) (σ : Equiv.Perm I) : ℝ := ∑ i, c i (σ i)

/-- Indicator of a directed exit. -/
def exit (s : Finset I) (i j : I) : ℝ := if i ∈ s ∧ j ∉ s then 1 else 0

/-- Number of departures from a family in one round. -/
def exits (s : Finset I) (σ : Equiv.Perm I) : ℝ := bill (exit s) σ

variable {σ τ : Equiv.Perm I}

/-- Without an exit the orbit of a member of the family would stay inside forever. -/
theorem IsTour.one_le_exits (ht : IsTour σ) {s : Finset I} (hs : s.Nonempty)
    (ho : ∃ j, j ∉ s) : 1 ≤ exits s σ := by
  obtain ⟨i, hi⟩ := hs
  obtain ⟨j, hj⟩ := ho
  obtain ⟨n, hn⟩ := ht i j
  have he : ∃ k ∈ s, σ k ∉ s := by
    by_contra hnex
    have h (k : I) (hk : k ∈ s) : σ k ∈ s := by
      by_contra hnmem
      exact hnex ⟨k, hk, hnmem⟩
    have stay (m : ℕ) : (σ : I → I)^[m] i ∈ s := by
      induction m with
      | zero => exact hi
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        exact h _ ih
    exact hj (hn ▸ stay n.val)
  obtain ⟨k, hk, hk'⟩ := he
  calc
    1 = exit s k (σ k) := by simp [exit, hk, hk']
    _ ≤ exits s σ := Finset.single_le_sum (f := fun x ↦ exit s x (σ x))
      (fun x _ ↦ by unfold exit; split <;> simp) (Finset.mem_univ k)

/-- Origin and destination prices can be signed. Only exit charges need be nonnegative. -/
structure Prices (I J : Type*) [Fintype J] [DecidableEq I] (c : I → I → ℝ) where
  origin : I → ℝ
  dest : I → ℝ
  family : J → Finset I
  inside : ∀ k, (family k).Nonempty
  outside : ∀ k, ∃ j, j ∉ family k
  charge : J → ℝ
  nonneg : ∀ k, 0 ≤ charge k
  covers : ∀ i j, origin i + dest j + ∑ k, charge k * exit (family k) i j ≤ c i j

namespace Prices

variable {c : I → I → ℝ} (p : Prices I J c)

/-- Price of one departure and arrival per product and one exit per family. -/
def bound : ℝ := (∑ i, p.origin i) + (∑ i, p.dest i) + ∑ k, p.charge k

/-- Unpriced cost of a transition. -/
def slack (i j : I) : ℝ :=
  c i j - (p.origin i + p.dest j + ∑ k, p.charge k * exit (p.family k) i j)

/-- The accounting identity holds even for disconnected permutations. -/
theorem gap (σ : Equiv.Perm I) :
    bill c σ - p.bound = (∑ i, p.slack i (σ i)) +
      ∑ k, p.charge k * (exits (p.family k) σ - 1) := by
  have he : (∑ i, ∑ k, p.charge k * exit (p.family k) i (σ i)) =
      ∑ k, p.charge k * exits (p.family k) σ := by
    rw [Finset.sum_comm]
    simp only [exits, bill, Finset.mul_sum]
  simp only [slack, Finset.sum_sub_distrib, Finset.sum_add_distrib, Equiv.sum_comp σ p.dest,
    he, mul_sub, mul_one, bound, bill]
  ring

/-- A tour's excess charges are nonnegative. -/
theorem lower (ht : IsTour σ) : p.bound ≤ bill c σ := by
  rw [← sub_nonneg, p.gap]
  exact add_nonneg (Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (p.covers i (σ i)))
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (p.nonneg k)
      (sub_nonneg.mpr (ht.one_le_exits (p.inside k) (p.outside k))))

/-- Tight edges and no repeat exit from a positively priced family. -/
def Tight (σ : Equiv.Perm I) : Prop :=
  (∀ i, p.slack i (σ i) = 0) ∧ ∀ k, 0 < p.charge k → exits (p.family k) σ = 1

/-- Exactly the tight tours attain the price bound. -/
theorem equality_iff (ht : IsTour σ) : bill c σ = p.bound ↔ p.Tight σ := by
  rw [← sub_eq_zero, p.gap]
  have h (i : I) : 0 ≤ p.slack i (σ i) := sub_nonneg.mpr (p.covers i (σ i))
  have g (k : J) : 0 ≤ p.charge k * (exits (p.family k) σ - 1) :=
    mul_nonneg (p.nonneg k) (sub_nonneg.mpr (ht.one_le_exits (p.inside k) (p.outside k)))
  rw [add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun i _ ↦ h i)
    (Finset.sum_nonneg fun k _ ↦ g k), Fintype.sum_eq_zero_iff_of_nonneg h,
    Fintype.sum_eq_zero_iff_of_nonneg g]
  simp only [Tight, funext_iff, Pi.zero_apply]
  apply and_congr_right
  intro _
  constructor
  · intro hz k hk
    exact sub_eq_zero.mp ((mul_eq_zero.mp (hz k)).resolve_left hk.ne')
  · intro hz k
    rcases (p.nonneg k).eq_or_lt with he | he
    · rw [← he, zero_mul]
    · rw [hz k he, sub_self, mul_zero]

/-- One attaining order suffices to classify all optima, including ties. -/
theorem mem_maximizers_iff (ht : IsTour τ) (hp : p.Tight τ) :
    σ ∈ Choice.maximizers (Preference.ofUtility fun x ↦ -bill c x) {x | IsTour x} ↔
      IsTour σ ∧ p.Tight σ := by
  rw [Choice.mem_maximizers_ofUtility, isMaxOn_iff]
  constructor
  · rintro ⟨hs, hm⟩
    have hle : bill c σ ≤ bill c τ := neg_le_neg_iff.mp (hm τ ht)
    exact ⟨hs, (p.equality_iff hs).mp (le_antisymm
      (hle.trans_eq ((p.equality_iff ht).mpr hp)) (p.lower hs))⟩
  · rintro ⟨hs, he⟩
    exact ⟨hs, fun x hx ↦ neg_le_neg (((p.equality_iff hs).mpr he).trans_le (p.lower hx))⟩

end Prices

namespace Plant

/-- Products 0 and 1 require a wash before producing either of 2 and 3. -/
def wash : Fin 4 → Fin 4 → ℝ := exit {0, 1}

/-- One unit per wash with no other charges. -/
def prices : Prices (Fin 4) Unit wash where
  origin _ := 0
  dest _ := 0
  family _ := {0, 1}
  inside _ := ⟨0, by decide⟩
  outside _ := ⟨2, by decide⟩
  charge _ := 1
  nonneg _ := zero_le_one
  covers i j := by simp [wash]

/-- Grouped production in the order 0, 1, 2, 3. -/
def grouped : Equiv.Perm (Fin 4) where
  toFun := ![1, 2, 3, 0]
  invFun := ![3, 0, 1, 2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

/-- Alternating production in the order 0, 2, 1, 3. -/
def alternating : Equiv.Perm (Fin 4) where
  toFun := ![2, 3, 1, 0]
  invFun := ![3, 2, 0, 1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

/-- Two closed loops, one in each family. -/
def loops : Equiv.Perm (Fin 4) where
  toFun := ![1, 0, 3, 2]
  invFun := ![1, 0, 3, 2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

theorem grouped_tour : IsTour grouped := by
  unfold IsTour
  rw [Fintype.card_fin]
  decide

theorem alternating_tour : IsTour alternating := by
  unfold IsTour
  rw [Fintype.card_fin]
  decide

/-- Grouping saves one wash per round. -/
theorem bills : bill wash grouped = 1 ∧ bill wash alternating = 2 ∧ bill wash loops = 0 := by
  simp only [bill, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [wash, exit, grouped, alternating, loops]

theorem grouped_tight : prices.Tight grouped := by
  apply (prices.equality_iff grouped_tour).mp
  rw [bills.1]
  simp [Prices.bound, prices]

/-- Every optimal production order uses exactly one wash. -/
theorem optimal_iff {x : Equiv.Perm (Fin 4)} :
    x ∈ Choice.maximizers (Preference.ofUtility fun y ↦ -bill wash y) {y | IsTour y} ↔
      IsTour x ∧ bill wash x = 1 := by
  rw [prices.mem_maximizers_iff grouped_tour grouped_tight]
  refine and_congr_right fun ht ↦ ?_
  rw [← prices.equality_iff ht, ← (prices.equality_iff grouped_tour).mpr grouped_tight, bills.1]

/-- The zero-wash permutation fails the connectivity requirement. -/
theorem loops_not_tour : ¬IsTour loops := by
  intro ht
  have h := prices.lower ht
  rw [bills.2.2, ← (prices.equality_iff grouped_tour).mpr grouped_tight, bills.1] at h
  exact one_pos.not_ge h

end Plant

end MathEconLib.ChangeoverOrder
