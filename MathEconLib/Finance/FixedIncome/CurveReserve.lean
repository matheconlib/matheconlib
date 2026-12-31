/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A sharp reserve under a terminal discount quote

Payment `x i` is liabilities less asset proceeds at date `i + 1`. The last payment
is at date `n` and the observed zero-coupon price `q` is for date `n + 1`.
We stress present value over all weakly decreasing discount sequences between
today and the quote. Economically q lies in [0,1], including zero as a limiting
stress. The algebra needs only the upper bound.

Finite Abel summation expresses the gap to a candidate bound as a sum of
discount drops times prefix slacks. A single drop after a largest cumulative
liability attains the bound. All maximizing curves can split their drops only
among such dates. This prices a static reserve, without modeling refinancing.
-/

@[expose] public section

namespace MathEconLib.FixedIncome

open Finset

variable {n : ℕ} {q : ℝ} {d : ℕ → ℝ} (x : ℕ → ℝ)

/-- Discount restrictions through the quoted date. Later values are irrelevant. -/
structure FitsQuote (n : ℕ) (q : ℝ) (d : ℕ → ℝ) : Prop where
  today : d 0 = 1
  terminal : d (n + 1) = q
  decreasing : ∀ i ≤ n, d (i + 1) ≤ d i

/-- Undiscounted net liability through date k, including the empty prefix. -/
noncomputable def cumulativeLiability (x : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ range k, x i

/-- All discounting occurs between dates k and k + 1. -/
noncomputable def stepDiscount (q : ℝ) (k i : ℕ) : ℝ := if i ≤ k then 1 else q

theorem stepDiscount_fitsQuote (hq : q ≤ 1) {k : ℕ} (hk : k ≤ n) :
    FitsQuote n q (stepDiscount q k) where
  today := by simp [stepDiscount]
  terminal := by simp [stepDiscount, show ¬ n + 1 ≤ k by omega]
  decreasing i _ := by
    unfold stepDiscount
    split_ifs <;> first | exact le_rfl | exact hq | omega

/-- Exact slack to the bound obtained from a proposed peak cumulative liability M. -/
theorem quote_gap (hd : FitsQuote n q d) (M : ℝ) :
    q * cumulativeLiability x n + (1 - q) * M - ∑ i ∈ range n, d (i + 1) * x i =
      ∑ i ∈ range (n + 1), (d i - d (i + 1)) * (M - cumulativeLiability x i) := by
  have h := sum_range_sub (fun i ↦ d i * (cumulativeLiability x i - M)) n
  have he : ∀ i, d (i + 1) * (cumulativeLiability x (i + 1) - M) -
      d i * (cumulativeLiability x i - M) =
      (d i - d (i + 1)) * (M - cumulativeLiability x i) + d (i + 1) * x i := by
    intro i
    simp only [cumulativeLiability, sum_range_succ]
    ring
  have hz : cumulativeLiability x 0 = 0 := by simp [cumulativeLiability]
  simp only [he, sum_add_distrib, hz, hd.today] at h
  rw [sum_range_succ (n := n) (f := fun i ↦
    (d i - d (i + 1)) * (M - cumulativeLiability x i)), hd.terminal]
  linarith

/-- Every feasible curve respects the bound from any upper bound on prefix liabilities. -/
theorem quote_bound (hd : FitsQuote n q d) {M : ℝ}
    (hM : ∀ i ≤ n, cumulativeLiability x i ≤ M) :
    ∑ i ∈ range n, d (i + 1) * x i ≤ q * cumulativeLiability x n + (1 - q) * M := by
  rw [← sub_nonneg, quote_gap x hd]
  apply sum_nonneg
  intro i hi
  have hl := Nat.le_of_lt_succ (mem_range.mp hi)
  exact mul_nonneg (sub_nonneg.mpr (hd.decreasing i hl)) (sub_nonneg.mpr (hM i hl))

/-- Equality permits discount drops only at prefixes reaching the bound. -/
theorem quote_bound_eq_iff (hd : FitsQuote n q d) {M : ℝ}
    (hM : ∀ i ≤ n, cumulativeLiability x i ≤ M) :
    (∑ i ∈ range n, d (i + 1) * x i) = q * cumulativeLiability x n + (1 - q) * M ↔
      ∀ i ≤ n, d (i + 1) < d i → cumulativeLiability x i = M := by
  rw [eq_comm, ← sub_eq_zero, quote_gap x hd, sum_eq_zero_iff_of_nonneg]
  · simp only [mem_range, Nat.lt_succ_iff, mul_eq_zero, sub_eq_zero]
    constructor
    · intro h i hi hlt
      exact ((h i hi).resolve_left hlt.ne').symm
    · intro h i hi
      rcases (hd.decreasing i hi).eq_or_lt with he | hl
      · exact Or.inl he.symm
      · exact Or.inr (h i hi hl).symm
  · intro i hi
    have hl := Nat.le_of_lt_succ (mem_range.mp hi)
    exact mul_nonneg (sub_nonneg.mpr (hd.decreasing i hl)) (sub_nonneg.mpr (hM i hl))

/-- A peak exists for signed payments, including the empty horizon. -/
theorem exists_peak (n : ℕ) :
    ∃ k ≤ n, ∀ i ≤ n, cumulativeLiability x i ≤ cumulativeLiability x k := by
  simpa only [mem_range, Nat.lt_succ_iff] using
    (range (n + 1)).exists_max_image (cumulativeLiability x) (by simp)

/-- A single drop after any peak realizes the worst discounted liability. -/
theorem stepDiscount_attains (hq : q ≤ 1) {k : ℕ} (hk : k ≤ n)
    (hp : ∀ i ≤ n, cumulativeLiability x i ≤ cumulativeLiability x k) :
    (∑ i ∈ range n, stepDiscount q k (i + 1) * x i) =
      q * cumulativeLiability x n + (1 - q) * cumulativeLiability x k := by
  apply (quote_bound_eq_iff x (stepDiscount_fitsQuote hq hk) hp).mpr
  intro i _ h
  have he : i = k := by
    unfold stepDiscount at h
    split_ifs at h <;> first | omega | exact False.elim (lt_irrefl _ h)
  rw [he]

/-- The exact cash threshold. The floor at zero excludes negative reserves. -/
theorem reserve_iff (hq : q ≤ 1) {k : ℕ} (hk : k ≤ n)
    (hp : ∀ i ≤ n, cumulativeLiability x i ≤ cumulativeLiability x k) (B : ℝ) :
    (0 ≤ B ∧ ∀ c, FitsQuote n q c → ∑ i ∈ range n, c (i + 1) * x i ≤ B) ↔
      max 0 (q * cumulativeLiability x n + (1 - q) * cumulativeLiability x k) ≤ B := by
  rw [max_le_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h _ hc ↦ (quote_bound x hc hp).trans h⟩
  rw [← stepDiscount_attains x hq hk hp]
  exact h _ (stepDiscount_fitsQuote hq hk)

/-- With an interval of possible terminal prices, the lowest quote is worst even for
signed payments. This uses the fact that the final prefix cannot exceed the peak. -/
theorem interval_reserve_iff {lo hi : ℝ} (hl : lo ≤ hi) (hu : hi ≤ 1) {k : ℕ} (hk : k ≤ n)
    (hp : ∀ i ≤ n, cumulativeLiability x i ≤ cumulativeLiability x k) (B : ℝ) :
    (0 ≤ B ∧ ∀ r, lo ≤ r → r ≤ hi → ∀ c, FitsQuote n r c →
      ∑ i ∈ range n, c (i + 1) * x i ≤ B) ↔
      max 0 (lo * cumulativeLiability x n + (1 - lo) * cumulativeLiability x k) ≤ B := by
  constructor
  · rintro ⟨hB, h⟩
    exact (reserve_iff x (hl.trans hu) hk hp B).mp ⟨hB, h lo le_rfl hl⟩
  · intro h
    obtain ⟨hB, hb⟩ := max_le_iff.mp h
    refine ⟨hB, fun r hr _ _ hc ↦ (quote_bound x hc hp).trans (le_trans ?_ hb)⟩
    linarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr (hp n le_rfl))]

end MathEconLib.FixedIncome
