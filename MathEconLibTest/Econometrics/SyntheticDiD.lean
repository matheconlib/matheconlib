/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

import MathEconLibExamples.Econometrics.SyntheticDiD.Bounds
import MathEconLibExamples.Econometrics.SyntheticDiD.Paper
import MathEconLibExamples.Econometrics.SyntheticDiD.LinearPrograms
import MathEconLibExamples.Econometrics.SyntheticDiD.Sampling
import MathEconLib.Probability.FinDist.Measure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A fitted synthetic DiD sign reversal

This constructed panel has two controls, one treated unit, three pre dates and
one post date. Every nonnegative unit ridge penalty selects uniform control
weights. Unregularized time fitting admits a continuum of global minimizers,
whose estimates fill the interval `[-1, 1]`. These are finite optimization and
arithmetic statements. The final examples compare two explicit causal restrictions
on the untreated panel. A final finite sampling example proves its joint error
bound under an explicitly constructed four-outcome law.
-/

set_option linter.privateModule false
open MathEconLib.Probability MathEconLib.Examples.Econometrics.SyntheticDiD
open BigOperators

namespace MathEconLibTest.Econometrics.SyntheticDiD

noncomputable section

/-- Control rows are `0,2,3|2` and `2,4,3|4`; the treated row is `1,5,4|4`. -/
def panel : Panel (Fin 2) Unit (Fin 3) Unit
  | .inl c, .inl b => ![![0, 2, 3], ![2, 4, 3]] c b
  | .inl c, .inr _ => ![2, 4] c
  | .inr _, .inl b => ![1, 5, 4] b
  | .inr _, .inr _ => 4

private def x : Fin 2 → Fin 3 → ℝ := fun c b ↦ panel (.inl c) (.inl b)
private def y : Fin 3 → ℝ := fun b ↦ panel (.inr ()) (.inl b)

/-- Completed squares prove the global unit optimum without assuming a solver's output. -/
theorem unit_loss_formula (r : ℝ) (w : FinDist (Fin 2)) (a : ℝ) :
    loss x y r w a = 2 + r / 2 + (2 / 3 + r / 2) * (2 * w 0 - 1)^2 +
      3 * (a - (4 * w 0 + 1) / 3)^2 := by
  have hw : w 1 = 1 - w 0 := by have h := w.sum_pmf_two; change w 0 + w 1 = 1 at h; linarith
  simp [loss, x, y, panel, FinDist.expect, Fin.sum_univ_succ, hw]
  ring

/-- Uniform donor weights and intercept one globally minimize every nonnegative ridge objective. -/
theorem uniform_isFit (r : ℝ) (hr : 0 ≤ r) : IsFit x y r FinDist.uniform 1 := by
  intro w a
  rw [unit_loss_formula, unit_loss_formula]
  norm_num [FinDist.uniform_pmf]
  have h := mul_nonneg (show 0 ≤ 2 / 3 + r / 2 by positivity)
    (sq_nonneg (2 * w 0 - 1))
  nlinarith [sq_nonneg (a - (4 * w 0 + 1) / 3)]

/-- The unit weights are unique even at zero ridge in this panel. -/
theorem unit_weights_unique (r : ℝ) (hr : 0 ≤ r)
    (w : FinDist (Fin 2)) (a : ℝ) (hw : IsFit x y r w a) :
    w = FinDist.uniform := by
  have h := hw FinDist.uniform 1
  rw [unit_loss_formula, unit_loss_formula] at h
  norm_num [FinDist.uniform_pmf] at h
  have hs := sq_nonneg (2 * w 0 - 1)
  have hrp := mul_nonneg hr hs
  have he : w 0 = 1 / 2 := by
    nlinarith [sq_nonneg (a - (4 * w 0 + 1) / 3)]
  apply FinDist.ext
  intro c
  fin_cases c <;> norm_num [FinDist.uniform_pmf]
  · exact he
  · have hsum := w.sum_pmf_two
    change w 0 + w 1 = 1 at hsum
    linarith

/-- The single treated unit and single post date both carry mass one. -/
def point : FinDist Unit := FinDist.pure ()

private def timeX : Fin 3 → Fin 2 → ℝ := fun b c ↦ panel (.inl c) (.inl b)
private def timeY : Fin 2 → ℝ := fun c ↦ panel (.inl c) (.inr ())

/-- A continuum of time weights supported on the first two dates. -/
def timeWeights (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) : FinDist (Fin 3) :=
  ⟨![p, 1 - p, 0], by
    intro b
    fin_cases b
    · exact hp.1
    · exact sub_nonneg.mpr hp.2
    · exact le_rfl
  , by simp [Fin.sum_univ_succ]⟩

@[simp] theorem timeWeights_apply (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (b : Fin 3) :
    timeWeights p hp b = ![p, 1 - p, 0] b := rfl

/-- All these time fits attain the global lower bound zero. -/
theorem timeWeights_isFit (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    IsFit timeX timeY 0 (timeWeights p hp) (2 * p) := by
  intro v a
  have hz : loss timeX timeY 0 (timeWeights p hp) (2 * p) = 0 := by
    simp [loss, timeX, timeY, panel, FinDist.expect, Fin.sum_univ_succ]
    ring
  rw [hz]
  simp only [loss, zero_mul, add_zero]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- With uniform unit weights the contrast depends on the difference of the first two masses. -/
theorem contrast_formula (l : FinDist (Fin 3)) :
    contrast FinDist.uniform point l point panel = l 0 - l 1 := by
  have h := l.sum_one
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
  change l 0 + (l 1 + l 2) = 1 at h
  simp [contrast, point, panel, FinDist.expect, Fin.sum_univ_succ]
  linarith

/-- Holding calendar weights fixed, fitting donors alone gives a single number.
Allowing the time optimizer to vary is a distinct step. -/
theorem fixed_dates (l : FinDist (Fin 3)) :
    donorEstimates point l point panel (9 / 2) = {l 0 - l 1} := by
  have hw : unitFit point panel (9 / 2) FinDist.uniform 1 := by
    have h := uniform_isFit (9 / 2) (by norm_num)
    unfold x y at h
    simpa only [unitFit, point, FinDist.expect_pure] using h
  have he : l 0 - l 1 ∈ donorEstimates point l point panel (9 / 2) :=
    ⟨_, _, hw, contrast_formula l⟩
  ext θ
  constructor
  · intro h
    exact donorEstimates_unique point l point panel (by norm_num : (0 : ℝ) < 9 / 2) h he
  · rintro rfl
    exact he

/-- Every number in `[-1,1]`, and no other number, is an exactly fitted estimate. -/
theorem estimates_eq_interval (r : ℝ) (hr : 0 ≤ r) :
    estimates point point panel r 0 = Set.Icc (-1) 1 := by
  ext θ
  constructor
  · rintro ⟨w, l, a, b, hw, _, hθ⟩
    have hw' : IsFit x y r w a := by
      unfold x y
      simpa only [unitFit, point, FinDist.expect_pure] using hw
    rw [unit_weights_unique r hr w a hw', contrast_formula] at hθ
    have h0 := l.nonneg 0
    have h1 := l.nonneg 1
    have h0' := l.pmf_le_one 0
    have h1' := l.pmf_le_one 1
    change 0 ≤ l 0 at h0
    change 0 ≤ l 1 at h1
    change l 0 ≤ 1 at h0'
    change l 1 ≤ 1 at h1'
    constructor <;> linarith
  · intro hθ
    have hp : (θ + 1) / 2 ∈ Set.Icc (0 : ℝ) 1 := by
      constructor <;> linarith [hθ.1, hθ.2]
    refine ⟨FinDist.uniform, timeWeights ((θ + 1) / 2) hp, 1, θ + 1, ?_, ?_, ?_⟩
    · have h := uniform_isFit r hr
      unfold x y at h
      simpa only [unitFit, point, FinDist.expect_pure] using h
    · have h := timeWeights_isFit ((θ + 1) / 2) hp
      unfold timeX timeY at h
      simpa only [timeFit, point, FinDist.expect_pure,
        mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using h
    · rw [contrast_formula]
      simp
      ring

/-- The anchored time-fit polytope is the edge with zero mass on date two.
The two linear-program endpoints therefore reproduce the full fitted range. -/
example : (fun v : FinDist (Fin 3) ↦ v 0 - v 1) '' {v | v 2 = 0} =
    Set.Icc (-1) 1 := by
  have hw : unitFit point panel (9 / 2) FinDist.uniform 1 := by
    have h := uniform_isFit (9 / 2) (by norm_num)
    unfold x y at h
    simpa only [unitFit, point, FinDist.expect_pure] using h
  have hl : timeFit point panel 0 (timeWeights 0 (by norm_num)) 0 := by
    have h := timeWeights_isFit 0 (by norm_num)
    unfold timeX timeY at h
    simpa only [timeFit, point, FinDist.expect_pure, mul_zero] using h
  have hLP := estimates_eq_timeLP FinDist.uniform point
    (timeWeights 0 (by norm_num)) point (by norm_num : (0 : ℝ) < 9 / 2) hw hl 0
  have hface (v : FinDist (Fin 3)) :
      (∀ c : Fin 2, v.expect (fun t ↦ panel (.inl c) (.inl t) - panel (.inl 0) (.inl t)) =
        (timeWeights 0 (by norm_num)).expect
          (fun t ↦ panel (.inl c) (.inl t) - panel (.inl 0) (.inl t))) ↔ v 2 = 0 := by
    have hsum := v.sum_one
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hsum
    change v 0 + (v 1 + v 2) = 1 at hsum
    constructor
    · intro h
      have h1 := h 1
      norm_num [FinDist.expect, panel, Fin.sum_univ_succ] at h1
      linarith
    · intro h c
      fin_cases c <;> norm_num [FinDist.expect, panel, Fin.sum_univ_succ]
      linarith
  simp_rw [hface, ← contrast_eq_time, contrast_formula] at hLP
  rw [← hLP]
  exact estimates_eq_interval _ (by norm_num)

/-- Opposite signs arise from actual global minimizers on the same data. -/
theorem opposite_signs (r : ℝ) (hr : 0 ≤ r) :
    (-1 : ℝ) ∈ estimates point point panel r 0 ∧
      (1 : ℝ) ∈ estimates point point panel r 0 := by
  rw [estimates_eq_interval r hr]
  norm_num

private def swapTime (l : FinDist (Fin 3)) : FinDist (Fin 3) :=
  ⟨![l 1, l 0, l 2], by
    intro b
    fin_cases b <;> change 0 ≤ l _ <;> exact l.nonneg _
  , by
    have h := l.sum_one
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
    change l 0 + (l 1 + l 2) = 1 at h
    simp [Fin.sum_univ_succ]
    linarith⟩

private theorem swapTime_apply (l : FinDist (Fin 3)) (b : Fin 3) :
    swapTime l b = ![l 1, l 0, l 2] b := rfl

private theorem loss_swapTime (s a : ℝ) (l : FinDist (Fin 3)) :
    loss timeX timeY s (swapTime l) (a + 2 * (l 1 - l 0)) =
      loss timeX timeY s l a := by
  simp [loss, timeX, timeY, panel, FinDist.expect, Fin.sum_univ_succ, swapTime_apply]
  ring

/-- Every positive time ridge penalty resolves this example's sign ambiguity at zero. -/
theorem positive_time_ridge_zero (r s : ℝ) (hr : 0 ≤ r) (hs : 0 < s)
    (θ : ℝ) (hθ : θ ∈ estimates point point panel r s) : θ = 0 := by
  obtain ⟨w, l, a, b, hw, hl, hθ⟩ := hθ
  have hw' : IsFit x y r w a := by
    unfold x y
    simpa only [unitFit, point, FinDist.expect_pure] using hw
  have hl' : IsFit timeX timeY s l b := by
    unfold timeX timeY
    simpa only [timeFit, point, FinDist.expect_pure] using hl
  have hswap : IsFit timeX timeY s (swapTime l) (b + 2 * (l 1 - l 0)) := by
    intro v c
    rw [loss_swapTime]
    exact hl' v c
  have he : l = swapTime l := IsFit.weights_unique timeX timeY hs hl' hswap
  have he' := congrArg (fun v : FinDist (Fin 3) ↦ v 0) he
  simp only [swapTime_apply, Matrix.cons_val_zero] at he'
  rw [unit_weights_unique r hr w a hw', contrast_formula] at hθ
  linarith

/-- Positive time ridge changes the attainable set from an interval to the singleton zero. -/
theorem positive_time_ridge_singleton (r s : ℝ) (hr : 0 ≤ r) (hs : 0 < s) :
    estimates point point panel r s = {0} := by
  ext θ
  constructor
  · intro hθ
    exact positive_time_ridge_zero r s hr hs θ hθ
  · intro hθ
    have he : θ = 0 := hθ
    obtain ⟨z, hz⟩ := estimates_nonempty point point panel r s
    have hz0 := positive_time_ridge_zero r s hr hs z hz
    simpa only [hz0, he] using hz

/-- The paper's own donor tuning is positive in this example. The pooled
differences are 2, 1, 2, −1. Their variance with the paper divisor is 3/2. -/
theorem panel_ridge : paperRidge (n := 1) panel = 9 / 2 := by
  norm_num [paperRidge, sigmaSquared, meanDonorDifference, donorDifference,
    panel, Fin.sum_univ_succ]

private theorem uniform_point : (FinDist.uniform : FinDist Unit) = point := by
  exact FinDist.eq_pure_of_pmf_eq_one (a := ()) (by simp)

/-- The full regression estimator with the paper's tuning admits all these values. -/
theorem paper_interval : paperEstimates (n := 1) panel = Set.Icc (-1) 1 := by
  rw [paperEstimates, uniform_point, panel_ridge]
  exact estimates_eq_interval _ (by norm_num)

example : regressionEstimates FinDist.uniform FinDist.uniform panel (9 / 2) 0 =
    Set.Icc (-1) 1 := by
  rw [← estimates_eq_regressionEstimates, uniform_point]
  exact estimates_eq_interval _ (by norm_num)

/-- A single valid optimum gives the full interval at zero tolerated drift. -/
example : effects point point panel (9 / 2) 0 (someFit 0) = Set.Icc (-1) 1 := by
  rw [effects_someFit_zero, estimates_eq_interval _ (by norm_num)]

/-- Validity for every optimum first becomes possible at tolerance one. -/
theorem compatible_all (δ : ℝ) :
    (effects point point panel (9 / 2) 0 (everyFit δ)).Nonempty ↔ 1 ≤ δ := by
  have h := estimates_eq_interval (9 / 2) (by norm_num)
  rw [everyFit_compatible_iff _ _ _ _ _ δ (-1) 1 (by rw [h]; exact isLeast_Icc (by norm_num))
    (by rw [h]; exact isGreatest_Icc (by norm_num))]
  norm_num

/-- At that threshold the common effect is forced to zero by the assumption. -/
example : effects point point panel (9 / 2) 0 (everyFit 1) = {0} := by
  have h := estimates_eq_interval (9 / 2) (by norm_num)
  rw [effects_everyFit_eq _ _ _ _ _ 1 (-1) 1 (by rw [h]; exact isLeast_Icc (by norm_num))
    (by rw [h]; exact isGreatest_Icc (by norm_num))]
  norm_num

open MathEconLib.Examples.Econometrics.StaggeredDiD.Sensitivity

/-- One admissible world must attain both the effect and the untreated mean.
Every marginal value is feasible in its own interval, but the two values must add to four. -/
theorem joint_effect_mean :
    identify (⟨point, point, 9 / 2, 0, someFit 0⟩ : DriftRule (Fin 2) Unit (Fin 3) Unit)
      Joint.attMean panel =
    (fun x : ℝ ↦ (x, 4 - x)) '' Set.Icc (-1) 1 := by
  let d : DriftRule (Fin 2) Unit (Fin 3) Unit := ⟨point, point, 9 / 2, 0, someFit 0⟩
  have hp : postMean point point panel = 4 := by
    simp [postMean, point, FinDist.expect_pure, panel]
  have ht : identify d Effect.att panel = Set.Icc (-1) 1 := by
    change effects point point panel (9 / 2) 0 (someFit 0) = _
    rw [effects_someFit_zero, estimates_eq_interval _ (by norm_num)]
  change identify d Joint.attMean panel = (fun x : ℝ ↦ (x, 4 - x)) '' Set.Icc (-1) 1
  rw [identify_joint_eq, ← ht, identify_att_eq, Set.image_image]
  have hpost : TreatedMean.post d panel = 4 := hp
  simp only [hpost, sub_sub_cancel]

/-- Individually feasible marginal values need not form an attainable pair. -/
example :
    ((1, 5) : ℝ × ℝ) ∉ identify
      (⟨point, point, 9 / 2, 0, someFit 0⟩ : DriftRule (Fin 2) Unit (Fin 3) Unit)
      Joint.attMean panel := by
  rw [joint_effect_mean]
  rintro ⟨x, _, h⟩
  have hx : x = 1 := congrArg Prod.fst h
  have hy : 4 - x = 5 := congrArg Prod.snd h
  linarith

/-- Only the treated post observation is noisy, with four equally likely shocks. -/
private def sampledPanel (z : Fin 4) : Panel (Fin 2) Unit (Fin 3) Unit
  | .inl c, t => panel (.inl c) t
  | .inr i, .inl b => panel (.inr i) (.inl b)
  | .inr _, .inr _ => 4 + ![0, 1 / 4, -1 / 4, 1] z

/-- The simultaneous sampling transfer applies to all donor and time weights,
drift budgets and compatible targets. Here the radius is one half and its joint
failure probability is proved from the constructed four-point law. -/
example : (FinDist.uniform : FinDist (Fin 4)).toMeasure.real
    {z | ∃ (w : FinDist (Fin 2)) (l : FinDist (Fin 3))
      (δ : Fin 2 × Fin 3 → ℝ) (θ : ℝ),
      θ ∈ band (cellPayoff point point panel) δ ∧
        cellAverage w l δ + 1 / 2 <
          |contrast w point l point (sampledPanel z) - θ|} ≤ 1 / 4 := by
  have herror (z : Fin 4) (j : Fin 2 × Fin 3) :
      cellPayoff point point (sampledPanel z) j - cellPayoff point point panel j =
        ![0, 1 / 4, -1 / 4, 1] z := by
    simp [cellPayoff, sampledPanel, panel, point, FinDist.expect_pure]
  have hevent : {z : Fin 4 | ∃ j : Fin 2 × Fin 3,
      (1 / 2 : ℝ) < |cellPayoff point point (sampledPanel z) j -
        cellPayoff point point panel j|} = {3} := by
    ext z
    simp only [herror]
    fin_cases z <;> norm_num
  have hjoint : (FinDist.uniform : FinDist (Fin 4)).toMeasure.real
      {z | ∃ j : Fin 2 × Fin 3,
        (1 / 2 : ℝ) < |cellPayoff point point (sampledPanel z) j -
          cellPayoff point point panel j|} ≤ 1 / 4 := by
    rw [hevent, FinDist.toMeasure_real_apply _ (measurableSet_singleton _)]
    norm_num [FinDist.probEvent_eq_sum_ite, FinDist.uniform_pmf, Fin.sum_univ_succ]
  simpa only [cellAverage, FinDist.expect_const] using
    (simultaneous_contrast_failure_le_of_joint point point
      (X := sampledPanel) (d := cellPayoff point point panel)
      (r := fun _ _ ↦ 1 / 2) hjoint)

end
end MathEconLibTest.Econometrics.SyntheticDiD
