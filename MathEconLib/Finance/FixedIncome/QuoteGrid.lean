/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Finance.FixedIncome.CurveReserve
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sharp reserves from multiple zero-coupon prices

For each consecutive pair of observed maturities, find the largest **global**
cumulative liability from the left date up to but excluding the right date.
Multiply it by the price drop between the quotes. Add these contributions to
the final price times total liability, then floor the result at zero once.

A single discount curve realizes all interval peaks simultaneously. Cash flows
on an interior quoted date enter the cumulative liability at that date. Equal
adjacent prices and signed cash flows require no separate conventions.
-/

@[expose] public section

namespace MathEconLib.FixedIncome

open Finset

/-- Dates and prices are used only through index m. Date zero is today. -/
structure QuoteGrid (n m : ℕ) where
  /-- Calendar maturity of each quote, including today at index zero. -/
  date : ℕ → ℕ
  /-- Present price of one unit payable at the corresponding maturity. -/
  price : ℕ → ℝ
  start : date 0 = 0
  finish : date m = n + 1
  ordered : StrictMonoOn date (Set.Iic m)
  today : price 0 = 1
  falling : ∀ j < m, price (j + 1) ≤ price j
  nonneg : 0 ≤ price m

namespace QuoteGrid

variable {n m : ℕ} (g : QuoteGrid n m) (x : ℕ → ℝ) (k : ℕ → ℕ)

/-- A curve calibrated to all observed prices. -/
def Fits (d : ℕ → ℝ) : Prop :=
  FitsQuote n (g.price m) d ∧ ∀ j ≤ m, d (g.date j) = g.price j

/-- A choice of one peak cumulative liability per interval. -/
def Peaks : Prop :=
  ∀ j < m, g.date j ≤ k j ∧ k j < g.date (j + 1) ∧
    ∀ i, g.date j ≤ i → i < g.date (j + 1) →
      cumulativeLiability x i ≤ cumulativeLiability x (k j)

theorem exists_peaks : ∃ p, g.Peaks x p := by
  classical
  have h : ∀ j, ∃ i, j < m → g.date j ≤ i ∧ i < g.date (j + 1) ∧
      ∀ t, g.date j ≤ t → t < g.date (j + 1) →
        cumulativeLiability x t ≤ cumulativeLiability x i := by
    intro j
    by_cases hj : j < m
    · have hl := g.ordered (show j ≤ m by omega) (show j + 1 ≤ m by omega) (Nat.lt_succ_self j)
      obtain ⟨i, hi, hm⟩ := ((range (g.date (j + 1))).filter (g.date j ≤ ·)).exists_max_image
        (cumulativeLiability x) ⟨g.date j, mem_filter.mpr ⟨mem_range.mpr hl, le_rfl⟩⟩
      obtain ⟨ht, hs⟩ := mem_filter.mp hi
      exact ⟨i, fun _ ↦ ⟨hs, mem_range.mp ht, fun t a b ↦ hm t (mem_filter.mpr
        ⟨mem_range.mpr b, a⟩)⟩⟩
    · exact ⟨0, fun hlt ↦ (hj hlt).elim⟩
  choose p hp using h
  exact ⟨p, hp⟩

/-- The curve makes each observed price drop immediately after its selected peak. -/
noncomputable def stress (i : ℕ) : ℝ :=
  1 - ∑ j ∈ range m, if k j < i then g.price j - g.price (j + 1) else 0

private theorem stress_drop (i : ℕ) :
    g.stress k i - g.stress k (i + 1) =
      ∑ j ∈ range m, if k j = i then g.price j - g.price (j + 1) else 0 := by
  unfold stress
  rw [sub_sub_sub_cancel_left, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  split_ifs <;> first | omega | ring

theorem stress_fits (hp : g.Peaks x k) : g.Fits (g.stress k) := by
  have hc : ∀ l ≤ m, g.stress k (g.date l) = g.price l := by
    intro l hl
    have he : (range m).filter (fun j ↦ k j < g.date l) = range l := by
      ext j
      simp only [mem_filter, mem_range]
      constructor
      · rintro ⟨hj, h⟩
        by_contra! hle
        exact h.not_ge ((g.ordered.monotoneOn hl (le_of_lt hj) hle).trans (hp j hj).1)
      · intro hj
        have hjm := hj.trans_le hl
        exact ⟨hjm, (hp j hjm).2.1.trans_le (g.ordered.monotoneOn
          (show j + 1 ≤ m by omega) hl hj)⟩
    unfold stress
    rw [← sum_filter, he, sum_range_sub', g.today]
    ring
  refine ⟨⟨by simpa [g.start, g.today] using hc 0 (Nat.zero_le m),
    by simpa [g.finish] using hc m le_rfl, ?_⟩, hc⟩
  intro i _
  rw [← sub_nonneg, g.stress_drop]
  apply sum_nonneg
  intro j hj
  split
  · exact sub_nonneg.mpr (g.falling j (mem_range.mp hj))
  · exact le_rfl

/-- Worst valuation before applying the nonnegative cash constraint. -/
noncomputable def peakValue : ℝ :=
  g.price m * cumulativeLiability x n +
    ∑ j ∈ range m, (g.price j - g.price (j + 1)) * cumulativeLiability x (k j)

private theorem valuation {d : ℕ → ℝ} (hd : g.Fits d) :
    ∑ i ∈ range n, d (i + 1) * x i = g.price m * cumulativeLiability x n +
      ∑ i ∈ range (n + 1), (d i - d (i + 1)) * cumulativeLiability x i := by
  have h := quote_gap x hd.1 0
  simp only [zero_sub, mul_neg, sum_neg_distrib, mul_zero, add_zero] at h
  linarith

/-- Every calibrated curve is bounded by the weighted interval peaks. -/
theorem le_peakValue (hp : g.Peaks x k) {d : ℕ → ℝ} (hd : g.Fits d) :
    ∑ i ∈ range n, d (i + 1) * x i ≤ g.peakValue x k := by
  rw [g.valuation x hd, peakValue]
  apply add_le_add_right
  let f := fun i ↦ (d i - d (i + 1)) * cumulativeLiability x i
  let F := fun t ↦ ∑ i ∈ range t, f i
  have ht := sum_range_sub (fun j ↦ F (g.date j)) m
  rw [g.start, g.finish, show F 0 = 0 by simp [F], sub_zero] at ht
  change F (n + 1) ≤ _
  rw [← ht]
  apply sum_le_sum
  intro j hj
  have hjm := mem_range.mp hj
  have hjs : j + 1 ≤ m := hjm
  let a := g.date j
  let b := g.date (j + 1)
  have hab : a ≤ b := (hp j hjm).1.trans (hp j hjm).2.1.le
  have hbn : b ≤ n + 1 := g.finish ▸ g.ordered.monotoneOn hjs (le_refl m) hjs
  have hs : F b - F a = ∑ i ∈ range (b - a), f (a + i) := by
    have h := sum_range_add f a (b - a)
    rw [Nat.add_sub_of_le hab] at h
    unfold F
    rw [h, add_sub_cancel_left]
  have hdif : ∑ i ∈ range (b - a), (d (a + i) - d (a + i + 1)) =
      g.price j - g.price (j + 1) := by
    have h := sum_range_sub' (fun i ↦ d (a + i)) (b - a)
    rw [Nat.add_sub_of_le hab, Nat.add_zero, hd.2 j hjm.le, hd.2 (j + 1) hjs] at h
    exact h
  rw [hs, ← hdif, sum_mul]
  apply sum_le_sum
  intro i hi
  have hi' := mem_range.mp hi
  have hb : a + i < b := by omega
  exact mul_le_mul_of_nonneg_left ((hp j hjm).2.2 _ (Nat.le_add_right a i) hb)
    (sub_nonneg.mpr (hd.1.decreasing _ (by omega)))

/-- One calibrated curve attains the bound on all intervals simultaneously. -/
theorem stress_attains (hp : g.Peaks x k) :
    ∑ i ∈ range n, g.stress k (i + 1) * x i = g.peakValue x k := by
  rw [g.valuation x (g.stress_fits x k hp), peakValue]
  congr 1
  simp only [stress_drop, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  have hjm := mem_range.mp hj
  have hk : k j < n + 1 := (hp j hjm).2.1.trans_le
    ((g.ordered.monotoneOn (show j + 1 ≤ m from hjm) (le_refl m) hjm).trans_eq g.finish)
  rw [sum_eq_single_of_mem (k j) (mem_range.mpr hk)]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]

/-- The cash threshold is applied once, after netting across all maturities. -/
theorem reserve_iff (hp : g.Peaks x k) (B : ℝ) :
    (0 ≤ B ∧ ∀ d, g.Fits d → ∑ i ∈ range n, d (i + 1) * x i ≤ B) ↔
      max 0 (g.peakValue x k) ≤ B := by
  rw [max_le_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h _ hd ↦ (g.le_peakValue x k hp hd).trans h⟩
  rw [← g.stress_attains x k hp]
  exact h _ (g.stress_fits x k hp)

/-- Additional quotes weakly lower the reserve. The caller need only prove that
every curve fitting the finer grid also fits the original grid. -/
theorem reserve_mono {r : ℕ} (fine : QuoteGrid n r) (p : ℕ → ℕ)
    (hp : g.Peaks x k) (hf : fine.Peaks x p) (h : ∀ d, fine.Fits d → g.Fits d) :
    max 0 (fine.peakValue x p) ≤ max 0 (g.peakValue x k) := by
  apply max_le_max le_rfl
  rw [← fine.stress_attains x p hf]
  exact g.le_peakValue x k hp (h _ (fine.stress_fits x p hf))

end QuoteGrid

end MathEconLib.FixedIncome
