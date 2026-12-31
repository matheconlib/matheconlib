/-
Copyright (c) 2026 Bolton Bailey, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey, Bo Cowgill
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Module.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.Tactic.Linarith

/-!
# Weighted sums with nonnegative weights

Nonnegative weights `w` on a finite type are supported on maximizers of `f` exactly when
`∑ a, w a * f a` is at least `∑ a, v a * f a` for all nonnegative weights `v` with the same total.
The total may be zero, and the weights need not be normalized. When payoffs are weakly
ordered at all positive-weight terms, the sums with those weights are strictly ordered
exactly when a positive-weight term is strict.

## Main statements

* `Finset.sum_smul_lt_sum_smul_iff_of_le_on_pos`: Strict comparison for fixed weights.

* `Fintype.sum_mul_le_sum_mul_of_forall_pos_le`: Weights supported on maximizers attain the
  largest weighted sum among weights with the same total.
* `Fintype.le_of_pos_of_forall_sum_mul_le`: Conversely, weights attaining the largest weighted
  sum are supported on maximizers.
* `Fintype.forall_pos_le_iff_forall_sum_mul_le`: The two conditions are equivalent.

## Tags

weighted sum, maximizer, variational inequality
-/

@[expose] public section

open Finset

namespace Finset

/-- With nonnegative weights and weak dominance where the weight is positive, the weighted
sums are strictly ordered exactly when a positive-weight term is strict. -/
theorem sum_smul_lt_sum_smul_iff_of_le_on_pos {α V : Type*} [AddCommMonoid V] [Module ℝ V]
    [PartialOrder V] [IsOrderedAddMonoid V] [PosSMulMono ℝ V]
    (s : Finset α) (w : α → ℝ) {f g : α → V}
    (hw : ∀ a ∈ s, 0 ≤ w a) (hle : ∀ a ∈ s, 0 < w a → f a ≤ g a) :
    (∑ a ∈ s, w a • f a) < (∑ a ∈ s, w a • g a) ↔
      ∃ a ∈ s, 0 < w a ∧ f a < g a := by
  classical
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup ℝ
  let : PosSMulStrictMono ℝ V := PosSMulMono.toPosSMulStrictMono
  have hsum (u : α → V) :
      (∑ a ∈ s.filter (fun a ↦ 0 < w a), w a • u a) = ∑ a ∈ s, w a • u a := by
    apply Finset.sum_filter_of_ne
    intro a ha hne
    exact lt_of_le_of_ne (hw a ha) fun hz ↦ hne (by rw [← hz, zero_smul])
  have hwitness : (∃ a ∈ s, 0 < w a ∧ f a < g a) ↔
      ∃ a ∈ s.filter (fun a ↦ 0 < w a), f a < g a := by
    simp only [Finset.mem_filter, and_assoc]
  rw [← hsum f, ← hsum g, hwitness]
  have hle' (a : α) (ha : a ∈ s.filter (fun a ↦ 0 < w a)) : f a ≤ g a :=
    hle a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
  constructor
  · contrapose!
    intro hn
    exact (Finset.sum_congr rfl fun a ha ↦
      congrArg _ (((hle' a ha).lt_or_eq.resolve_left (hn a ha)).symm)).not_gt
  · rintro ⟨a, ha, hlt⟩
    exact Finset.sum_lt_sum (fun b hb ↦ smul_le_smul_of_nonneg_left (hle' b hb)
      (hw b (Finset.mem_filter.mp hb).1))
      ⟨a, ha, smul_lt_smul_of_pos_left hlt (Finset.mem_filter.mp ha).2⟩

end Finset

namespace Fintype

section ZeroSum

variable {ι M : Type*} [Fintype ι] [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M]
  {f g : ι → M}

/-- If a nonnegative function and a nonpositive function have the same sum, that sum is zero. -/
theorem sum_eq_zero_of_sum_eq_sum_of_nonneg_of_nonpos (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, g i ≤ 0)
    (h : ∑ i, f i = ∑ i, g i) : ∑ i, f i = 0 :=
  le_antisymm (h ▸ sum_nonpos hg) (sum_nonneg hf)

/-- If a nonnegative function and a nonpositive function have the same sum, the nonnegative
function vanishes. -/
theorem eq_zero_of_sum_eq_sum_of_nonneg_of_nonpos_left (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, g i ≤ 0)
    (h : ∑ i, f i = ∑ i, g i) (i : ι) : f i = 0 :=
  congrFun ((sum_eq_zero_iff_of_nonneg hf).1
    (sum_eq_zero_of_sum_eq_sum_of_nonneg_of_nonpos hf hg h)) i

/-- If a nonnegative function and a nonpositive function have the same sum, the nonpositive
function vanishes. -/
theorem eq_zero_of_sum_eq_sum_of_nonneg_of_nonpos_right (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, g i ≤ 0)
    (h : ∑ i, f i = ∑ i, g i) (i : ι) : g i = 0 :=
  congrFun ((sum_eq_zero_iff_of_nonpos hg).1
    (h ▸ sum_eq_zero_of_sum_eq_sum_of_nonneg_of_nonpos hf hg h)) i

end ZeroSum

variable {α : Type*} [Fintype α] {w v f : α → ℝ}

/-- The weighted sum of `f` under nonnegative weights is at most the total weight times the value
of `f` at a maximizer. -/
theorem sum_mul_le_sum_mul_of_forall_le (hv : ∀ a, 0 ≤ v a) {a₀ : α} (hf : ∀ a, f a ≤ f a₀) :
    ∑ a, v a * f a ≤ (∑ a, v a) * f a₀ := by
  rw [sum_mul]
  exact Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hf a) (hv a)

/-- Weights supported on maximizers of `f` give at least the weighted sum of any other
nonnegative weights with the same total. -/
theorem sum_mul_le_sum_mul_of_forall_pos_le (hv : ∀ a, 0 ≤ v a)
    (hsum : ∑ a, v a = ∑ a, w a) (h : ∀ a, 0 < w a → ∀ b, f b ≤ f a) :
    ∑ a, v a * f a ≤ ∑ a, w a * f a := by
  by_cases hpos : ∃ a, 0 < w a
  · obtain ⟨a₀, ha₀⟩ := hpos
    have hw' (a : α) : w a * f a₀ ≤ w a * f a := by
      rcases le_or_gt (w a) 0 with hle | ha
      · exact mul_le_mul_of_nonpos_left (h a₀ ha₀ a) hle
      · rw [le_antisymm (h a₀ ha₀ a) (h a ha a₀)]
    calc ∑ a, v a * f a ≤ (∑ a, v a) * f a₀ := sum_mul_le_sum_mul_of_forall_le hv (h a₀ ha₀)
      _ = ∑ a, w a * f a₀ := by rw [hsum, sum_mul]
      _ ≤ ∑ a, w a * f a := Finset.sum_le_sum fun a _ ↦ hw' a
  · push Not at hpos
    simp [eq_zero_of_sum_eq_sum_of_nonneg_of_nonpos_left hv hpos hsum,
      eq_zero_of_sum_eq_sum_of_nonneg_of_nonpos_right hv hpos hsum]

/-- Nonnegative weights whose weighted sum of `f` is at least that of every other nonnegative
weights with the same total put positive weight only on maximizers of `f`. -/
theorem le_of_pos_of_forall_sum_mul_le (hw : ∀ a, 0 ≤ w a)
    (h : ∀ v : α → ℝ, (∀ a, 0 ≤ v a) → ∑ a, v a = ∑ a, w a →
      ∑ a, v a * f a ≤ ∑ a, w a * f a)
    {a : α} (ha : 0 < w a) (b : α) : f b ≤ f a := by
  classical
  -- Move all of the weight on `a` to `b`.
  let v : α → ℝ := fun c ↦ w c + (if c = b then w a else 0) - (if c = a then w a else 0)
  have hv : ∀ c, 0 ≤ v c := by
    intro c
    simp only [v]
    split_ifs <;> subst_vars <;> linarith [hw c, ha]
  have hsum : ∑ c, v c = ∑ c, w c := by
    simp [v, sum_sub_distrib, sum_add_distrib]
  have hmul : ∑ c, v c * f c = ∑ c, w c * f c + w a * f b - w a * f a := by
    simp [v, sub_mul, add_mul, ite_mul, sum_sub_distrib, sum_add_distrib]
  have := h v hv hsum
  rw [hmul] at this
  nlinarith

/-- Nonnegative weights are supported on maximizers of `f` exactly when they maximize the weighted
sum of `f` among nonnegative weights with the same total. -/
theorem forall_pos_le_iff_forall_sum_mul_le (hw : ∀ a, 0 ≤ w a) :
    (∀ a, 0 < w a → ∀ b, f b ≤ f a) ↔
      ∀ v : α → ℝ, (∀ a, 0 ≤ v a) → ∑ a, v a = ∑ a, w a →
        ∑ a, v a * f a ≤ ∑ a, w a * f a :=
  ⟨fun h _ hv hsum ↦ sum_mul_le_sum_mul_of_forall_pos_le hv hsum h,
    fun h _ ha ↦ le_of_pos_of_forall_sum_mul_le hw h ha⟩

end Fintype
