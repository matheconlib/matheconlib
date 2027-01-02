/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Forecasting a third discount weight from two observed weights

Each type discounts geometrically with its own factor in [0,1]. A fixed population
distribution averages these weights across types. The degree-three Hausdorff moment
bounds are sharp even among two-type populations. The endpoints 0 and 1 are allowed.
No stationarity of the aggregate discount rate is assumed.
-/

@[expose] public section

namespace MathEconLibExamples.DiscountMoments

open MathEconLib.Probability

/-- The first two aggregate weights bound the third for any finite population. -/
theorem forecast_bounds {ι : Type*} [Fintype ι] (p : FinDist ι) (x : ι → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) {m q : ℝ}
    (hm : p.expect x = m) (hq : p.expect (fun i => x i ^ 2) = q)
    (hm₀ : 0 < m) (hm₁ : m < 1) :
    q ^ 2 / m ≤ p.expect (fun i => x i ^ 3) ∧
      p.expect (fun i => x i ^ 3) ≤ q - (m - q) ^ 2 / (1 - m) := by
  have lo (t : ℝ) := p.expect_mono
    ((2 * t) • (fun i => x i ^ 2))
    ((fun i => x i ^ 3) + (t ^ 2) • x) (by
      intro i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [mul_nonneg (hx i).1 (sq_nonneg (x i - t))])
  have hi (t : ℝ) := p.expect_mono
    ((fun i => x i ^ 3) + (2 * t + t ^ 2) • x)
    (((1 + 2 * t) • (fun i => x i ^ 2)) + (fun _ => t ^ 2)) (by
      intro i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [mul_nonneg (sub_nonneg.mpr (hx i).2) (sq_nonneg (x i - t))])
  simp only [FinDist.expect_add, FinDist.expect_smul, FinDist.expect_const, smul_eq_mul,
    hm, hq] at lo hi
  constructor
  · have h := lo (q / m)
    field_simp at h ⊢
    linarith
  · have h := hi ((m - q) / (1 - m))
    have hpos := sub_pos.mpr hm₁
    let t := (m - q) / (1 - m)
    have e : q - (m - q) ^ 2 / (1 - m) =
        (1 + 2 * t) * q + t ^ 2 - (2 * t + t ^ 2) * m := by
      dsimp [t]
      field_simp
      ring
    rw [e]
    exact le_sub_iff_add_le.mpr h

/-- A population with share w at factor r and the rest at s. -/
noncomputable def weight (w r s : ℝ) (n : ℕ) : ℝ :=
  w * r ^ n + (1 - w) * s ^ n

/-- Every feasible interior mean admits both endpoint forecasts. The lower population
places its residual mass at zero and the upper population places it at one. -/
theorem sharp_forecasts {m q : ℝ} (hm : 0 < m) (hm' : m < 1)
    (hv : m ^ 2 ≤ q) (hq : q ≤ m) :
    (∃ w r : ℝ, w ∈ Set.Icc (0 : ℝ) 1 ∧ r ∈ Set.Icc (0 : ℝ) 1 ∧
      weight w r 0 1 = m ∧ weight w r 0 2 = q ∧ weight w r 0 3 = q ^ 2 / m) ∧
    (∃ w r : ℝ, w ∈ Set.Icc (0 : ℝ) 1 ∧ r ∈ Set.Icc (0 : ℝ) 1 ∧
      weight w r 1 1 = m ∧ weight w r 1 2 = q ∧
      weight w r 1 3 = q - (m - q) ^ 2 / (1 - m)) := by
  have hq₀ : 0 < q := lt_of_lt_of_le (pow_pos hm 2) hv
  have hn := sub_pos.mpr hm'
  have hd : 0 < 1 - 2 * m + q := by nlinarith [pow_pos hn 2]
  constructor
  · refine ⟨m ^ 2 / q, q / m, ⟨div_nonneg (sq_nonneg _) hq₀.le,
      (div_le_one hq₀).2 hv⟩, ⟨div_nonneg hq₀.le hm.le, (div_le_one hm).2 hq⟩, ?_⟩
    unfold weight
    refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring
  · let D := 1 - 2 * m + q
    have hD : D ≠ 0 := hd.ne'
    refine ⟨(1 - m) ^ 2 / D, (m - q) / (1 - m),
      ⟨div_nonneg (sq_nonneg _) hd.le, (div_le_one hd).2 (by nlinarith)⟩,
      ⟨div_nonneg (sub_nonneg.mpr hq) hn.le, (div_le_one hn).2 (by linarith)⟩, ?_⟩
    unfold weight
    refine ⟨?_, ?_, ?_⟩ <;> field_simp [hD, hn.ne'] <;> dsimp [D] <;> ring

end MathEconLibExamples.DiscountMoments
