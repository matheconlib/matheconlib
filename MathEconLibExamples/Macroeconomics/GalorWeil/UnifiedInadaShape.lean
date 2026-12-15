/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module
public import MathEconLibExamples.Macroeconomics.GalorWeil.UnifiedInada
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strict concavity and the right marginal gain at zero schooling

The first derivatives of the two pieces agree at the join. The argument
requires no second derivative at the join. This is a constructed example.

## References

Oded Galor and David N. Weil (2000), *Population, Technology, and Growth:
From Malthusian Stagnation to the Demographic Transition and Beyond*,
*American Economic Review* **90**(4), 806–828, Sections I–II.
[Paper](https://doi.org/10.1257/aer.90.4.806).
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology
namespace MathEconLibExamples.Macroeconomics.GalorWeil.Historical.Inada

def leftD (e : ℝ) := 42 * (9900 + 10 / Real.sqrt e) / 10201
def rightD (e : ℝ) := 42 / (1 + e)^2
def marginal (e : ℝ) := if e < 1 / 100 then leftD e else rightD e

private theorem sqrt_join : Real.sqrt (1 / 100) = 1 / 10 := by
  rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
  norm_num

theorem left_deriv {e : ℝ} (he : 0 < e) : HasDerivAt left (leftD e) e := by
  convert (((hasDerivAt_id e).const_mul 9900).add
    ((Real.hasDerivAt_sqrt he.ne').const_mul 20)).const_mul 42 |>.div_const 10201 using 1
  · rfl
  · dsimp [leftD]
    ring

theorem right_deriv {e : ℝ} (he : 0 ≤ e) : HasDerivAt right (rightD e) e := by
  convert ((hasDerivAt_id e).const_mul 42).div
    ((hasDerivAt_id e).const_add 1) (by linarith : 1 + e ≠ 0) using 1
  · rfl
  · dsimp [rightD]
    ring

theorem tangent_join : leftD (1 / 100) = rightD (1 / 100) := by
  unfold leftD rightD
  rw [sqrt_join]
  norm_num

private theorem gain_eq_left {e : ℝ} (he : e ≤ 1 / 100) : gain e = left e := by
  rcases he.eq_or_lt with rfl | h
  · change (if (1 / 100:ℝ) < 1 / 100 then _ else _) = _
    rw [ite_eq_right (lt_irrefl _)]
    exact join.symm
  · exact ite_eq_left h

private theorem gain_eq_right {e : ℝ} (he : 1 / 100 ≤ e) : gain e = right e :=
  ite_eq_right he.not_gt

theorem gain_deriv {e : ℝ} (he : 0 < e) : HasDerivAt gain (marginal e) e := by
  rcases lt_trichotomy e (1 / 100) with hlo | rfl | hhi
  · rw [marginal, ite_eq_left hlo]
    apply (left_deriv he).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds hlo] with x hx
    exact ite_eq_left hx
  · rw [marginal, ite_eq_right (lt_irrefl _)]
    have hl : HasDerivWithinAt gain (rightD (1 / 100)) (Iic (1 / 100)) (1 / 100) := by
      rw [← tangent_join]
      exact (left_deriv (by norm_num)).hasDerivWithinAt.congr
        (fun _ hx => gain_eq_left hx) (gain_eq_left le_rfl)
    have hr : HasDerivWithinAt gain (rightD (1 / 100)) (Ici (1 / 100)) (1 / 100) :=
      (right_deriv (by norm_num)).hasDerivWithinAt.congr
        (fun _ hx => gain_eq_right hx) (gain_eq_right le_rfl)
    exact hasDerivWithinAt_univ.mp (by simpa only [Iic_union_Ici] using hl.union hr)
  · rw [marginal, ite_eq_right hhi.le.not_gt]
    apply (right_deriv he.le).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hhi] with x hx
    exact ite_eq_right hx.le.not_gt

theorem gain_continuous : ContinuousOn gain (Ici 0) := by
  intro e he
  by_cases hz : e = 0
  · subst e
    have hl : Continuous left := by
      unfold left
      fun_prop
    apply (hl.continuousAt.congr_of_eventuallyEq ?_).continuousWithinAt
    filter_upwards [eventually_lt_nhds (show (0:ℝ) < 1 / 100 by norm_num)] with x hx
    exact ite_eq_left hx
  · exact (gain_deriv (lt_of_le_of_ne he (Ne.symm hz))).continuousAt.continuousWithinAt

theorem leftD_strictAnti : StrictAntiOn leftD (Ioi 0) := by
  intro x hx y _ hxy
  have hs : Real.sqrt x < Real.sqrt y := Real.sqrt_lt_sqrt hx.le hxy
  have hd := div_lt_div_of_pos_left (by norm_num : (0:ℝ) < 10)
    (Real.sqrt_pos.mpr hx) hs
  unfold leftD
  linarith

theorem rightD_strictAnti : StrictAntiOn rightD (Ici 0) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  unfold rightD
  apply div_lt_div_of_pos_left (by norm_num : (0:ℝ) < 42)
  · positivity
  · nlinarith

theorem marginal_strictAnti : StrictAntiOn marginal (Ioi 0) := by
  intro x hx y hy hxy
  by_cases hxl : x < 1 / 100
  · by_cases hyl : y < 1 / 100
    · simp only [marginal, ite_eq_left hxl, ite_eq_left hyl]
      exact leftD_strictAnti hx hy hxy
    · simp only [marginal, ite_eq_left hxl, ite_eq_right hyl]
      have h₁ := leftD_strictAnti hx (by norm_num : (1 / 100:ℝ) ∈ Ioi 0) hxl
      rw [tangent_join] at h₁
      exact lt_of_le_of_lt
        (rightD_strictAnti.antitoneOn (by norm_num) hy.le (le_of_not_gt hyl)) h₁
  · have hyl : ¬ y < 1 / 100 := by linarith
    simp only [marginal, ite_eq_right hxl, ite_eq_right hyl]
    exact rightD_strictAnti hx.le hy.le hxy

/-- Strict diminishing marginal gains hold globally, including across the splice. -/
theorem gain_strictConcave : StrictConcaveOn ℝ (Ici 0) gain := by
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0) gain_continuous
  intro x hx y hy hxy
  have hx' : 0 < x := by simpa only [interior_Ici, mem_Ioi] using hx
  have hy' : 0 < y := by simpa only [interior_Ici, mem_Ioi] using hy
  rw [(gain_deriv hx').deriv, (gain_deriv hy').deriv]
  exact marginal_strictAnti hx' hy' hxy

theorem gain_concave : ConcaveOn ℝ (Ici 0) gain := gain_strictConcave.concaveOn

/-- The actual positive-side derivative eventually exceeds every finite bound. -/
theorem marginal_unbounded (M : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e : ℝ, 0 < e → e < δ → M < deriv gain e := by
  let d := 1 / (100 * (|M| + 1))
  have hd : 0 < d := by unfold d; positivity
  refine ⟨min (1 / 100) (d^2), lt_min (by norm_num) (by positivity), ?_⟩
  intro e he hes
  obtain ⟨hsmall, hsq⟩ := lt_min_iff.mp hes
  have hs : 0 < Real.sqrt e := Real.sqrt_pos.mpr he
  have hsd : Real.sqrt e < d := (Real.sqrt_lt' hd).mpr hsq
  have ha := (lt_div_iff₀ (by positivity : 0 < 100 * (|M| + 1))).mp hsd
  have hms : M * Real.sqrt e < 1 / 100 := by
    nlinarith only [ha, mul_le_mul_of_nonneg_right (le_abs_self M) hs.le, hs]
  rw [(gain_deriv he).deriv, marginal, ite_eq_left hsmall]
  unfold leftD
  apply (lt_div_iff₀ (by norm_num : (0:ℝ) < 10201)).mpr
  apply (mul_lt_mul_iff_left₀ hs).mp
  have hid : (42 * (9900 + 10 / Real.sqrt e)) * Real.sqrt e =
      42 * (9900 * Real.sqrt e + 10) := by field_simp
  rw [hid]
  nlinarith only [hms, hs]

end MathEconLibExamples.Macroeconomics.GalorWeil.Historical.Inada
