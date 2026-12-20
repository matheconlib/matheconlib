/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Jensen

import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Income tax functions: average rates, net income and income splitting

An income tax is a function `T : ℝ → ℝ` from income to tax. Economic assumptions enter the
theorems, not the representation: convexity on the nonnegative incomes `Set.Ici 0`, `T 0 = 0`,
increments below income increments. Bracket schedules (`MathEconLib.Taxation.Brackets`) construct
such functions.

* `netIncome T x = x - T x`. Net income is strictly increasing on a set exactly when tax rises by
  less than income between any two of its points (`netIncome_lt_netIncome_iff`,
  `strictMonoOn_netIncome`): the division-free form of "every marginal rate is below one".
* `averageRate T x = T x / x`, totalized at zero income, where it equals `0` (`averageRate_zero`);
  its economic statements take positive incomes. When `T 0 = 0` it is the slope of `T` from `0`
  (`averageRate_eq_slope`), so for a convex tax it is nondecreasing on positive incomes
  (`monotoneOn_averageRate`) and lies below the rate on any later increment
  (`averageRate_le_div_sub`) and below the right marginal rate
  (`averageRate_le_rightDeriv`).
* Income splitting. If the average rate is nondecreasing on positive incomes and `T 0 = 0`, taxing
  a total once costs at least as much as taxing its nonnegative shares separately
  (`sum_tax_le_tax_sum`); this needs no convexity. For a convex tax, equal shares cost least among
  the splits into the same number of shares (`card_mul_tax_div_card_le_sum`, Jensen's inequality),
  which needs no normalization at zero. The inequalities are weak: a bracket schedule can tie
  across unequal splits.
-/

@[expose] public noncomputable section

namespace MathEconLib.Taxation

open Set

/-- Net income: income minus tax. -/
def netIncome (T : ℝ → ℝ) (x : ℝ) : ℝ := x - T x

/-- The average tax rate `T x / x`, totalized at zero income by Lean's `x / 0 = 0`. -/
def averageRate (T : ℝ → ℝ) (x : ℝ) : ℝ := T x / x

variable {T : ℝ → ℝ}

theorem netIncome_lt_netIncome_iff {x y : ℝ} :
    netIncome T x < netIncome T y ↔ T y - T x < y - x := by
  unfold netIncome
  constructor <;> intro <;> linarith

/-- Earning more leaves more after tax on `s` when tax rises by less than income on `s`. -/
theorem strictMonoOn_netIncome {s : Set ℝ} (h : ∀ x ∈ s, ∀ y ∈ s, x < y → T y - T x < y - x) :
    StrictMonoOn (netIncome T) s :=
  fun x hx y hy hxy ↦ netIncome_lt_netIncome_iff.2 (h x hx y hy hxy)

@[simp]
theorem averageRate_zero : averageRate T 0 = 0 := by
  simp [averageRate]

theorem averageRate_eq_slope (h0 : T 0 = 0) (x : ℝ) : averageRate T x = slope T 0 x := by
  simp [averageRate, slope_def_field, h0]

/-- For a convex tax with `T 0 = 0`, the average rate is nondecreasing on positive incomes. -/
theorem monotoneOn_averageRate (hT : ConvexOn ℝ (Ici 0) T) (h0 : T 0 = 0) :
    MonotoneOn (averageRate T) (Ioi 0) := by
  intro x (hx : 0 < x) y (hy : 0 < y) hxy
  have h := hT.slope_mono (show (0 : ℝ) ∈ Ici 0 from le_rfl) ⟨hx.le, hx.ne'⟩ ⟨hy.le, hy.ne'⟩ hxy
  rwa [averageRate_eq_slope h0, averageRate_eq_slope h0]

/-- For a convex tax with `T 0 = 0`, the average rate at a positive income is at most the rate on
any later increment. -/
theorem averageRate_le_div_sub (hT : ConvexOn ℝ (Ici 0) T) (h0 : T 0 = 0) {x y : ℝ} (hx : 0 < x)
    (hxy : x < y) : averageRate T x ≤ (T y - T x) / (y - x) := by
  simpa [averageRate, h0] using
    hT.slope_mono_adjacent (show (0 : ℝ) ∈ Ici 0 from le_rfl) (hx.trans hxy).le hx hxy

/-- For a convex tax with `T 0 = 0`, the average rate at a positive income is at most the
right marginal rate. -/
theorem averageRate_le_rightDeriv (hT : ConvexOn ℝ (Ici 0) T) (h0 : T 0 = 0)
    {x : ℝ} (hx : 0 < x) : averageRate T x ≤ derivWithin T (Ici x) x := by
  have hi : x ∈ interior (Ici (0 : ℝ)) := by simpa [interior_Ici] using hx
  rw [averageRate_eq_slope h0, ← derivWithin_Ioi_eq_Ici]
  exact (hT.slope_le_leftDeriv_of_mem_interior self_mem_Ici hi hx).trans
    (hT.leftDeriv_le_rightDeriv_of_mem_interior hi)

/-- Taxing a total once costs at least as much as taxing its nonnegative shares separately, when
the average rate is nondecreasing on positive incomes and `T 0 = 0`. -/
theorem sum_tax_le_tax_sum (hm : MonotoneOn (averageRate T) (Ioi 0)) (h0 : T 0 = 0) {ι : Type*}
    (s : Finset ι) {x : ι → ℝ} (hx : ∀ i ∈ s, 0 ≤ x i) :
    ∑ i ∈ s, T (x i) ≤ T (∑ i ∈ s, x i) := by
  set X := ∑ i ∈ s, x i with hX
  rcases (Finset.sum_nonneg hx).eq_or_lt with hX0 | hXpos
  · have hz : ∀ i ∈ s, x i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hx).1 hX0.symm
    rw [hX, ← hX0, h0]
    exact (Finset.sum_eq_zero fun i hi ↦ by rw [hz i hi, h0]).le
  · have key : ∀ i ∈ s, T (x i) ≤ T X / X * x i := by
      intro i hi
      rcases (hx i hi).eq_or_lt with h | h
      · rw [← h, h0, mul_zero]
      · exact (div_le_iff₀ h).1 (hm h hXpos (Finset.single_le_sum hx hi))
    calc ∑ i ∈ s, T (x i) ≤ ∑ i ∈ s, T X / X * x i := Finset.sum_le_sum key
      _ = T X := by rw [← Finset.mul_sum, ← hX, div_mul_cancel₀ _ hXpos.ne']

/-- Two incomes: taxing them jointly costs at least as much as taxing them separately. -/
theorem tax_add_tax_le (hm : MonotoneOn (averageRate T) (Ioi 0)) (h0 : T 0 = 0) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : T a + T b ≤ T (a + b) := by
  simpa [Fin.sum_univ_two] using sum_tax_le_tax_sum hm h0 Finset.univ (x := ![a, b])
    fun i _ ↦ by fin_cases i <;> simp [ha, hb]

/-- Splitting a total into shares lowers the tax, for a convex tax with `T 0 = 0`. -/
theorem sum_tax_le_tax_sum_of_convexOn (hT : ConvexOn ℝ (Ici 0) T) (h0 : T 0 = 0) {ι : Type*}
    (s : Finset ι) {x : ι → ℝ} (hx : ∀ i ∈ s, 0 ≤ x i) :
    ∑ i ∈ s, T (x i) ≤ T (∑ i ∈ s, x i) :=
  sum_tax_le_tax_sum (monotoneOn_averageRate hT h0) h0 s hx

/-- Equal sharing minimizes the total tax of a convex tax: splitting a total into the `#s` equal
shares costs at most any split into `#s` nonnegative shares (Jensen's inequality). -/
theorem card_mul_tax_div_card_le_sum (hT : ConvexOn ℝ (Ici 0) T) {ι : Type*} (s : Finset ι)
    (hs : s.Nonempty) {x : ι → ℝ} (hx : ∀ i ∈ s, 0 ≤ x i) :
    s.card * T ((∑ i ∈ s, x i) / s.card) ≤ ∑ i ∈ s, T (x i) := by
  have hn : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have h := hT.map_sum_le (t := s) (w := fun _ ↦ (s.card : ℝ)⁻¹) (p := x)
    (fun _ _ ↦ by positivity) (by simp [Finset.sum_const, hn.ne']) hx
  simp only [smul_eq_mul, ← Finset.mul_sum] at h
  have hn' := hn.ne'
  rw [div_eq_inv_mul]
  calc (s.card : ℝ) * T ((s.card : ℝ)⁻¹ * ∑ i ∈ s, x i)
      ≤ s.card * ((s.card : ℝ)⁻¹ * ∑ i ∈ s, T (x i)) := by gcongr
    _ = ∑ i ∈ s, T (x i) := by field_simp

/-- Two incomes: equal sharing costs at most taxing them separately. -/
theorem two_mul_tax_half_le (hT : ConvexOn ℝ (Ici 0) T) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * T ((a + b) / 2) ≤ T a + T b := by
  simpa [Fin.sum_univ_two] using card_mul_tax_div_card_le_sum hT Finset.univ
    Finset.univ_nonempty (x := ![a, b]) fun i _ ↦ by fin_cases i <;> simp [ha, hb]

end MathEconLib.Taxation
