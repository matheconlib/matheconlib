/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Statistics.EmpiricalProcess.Interval
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Tactic.FunProp

/-!
# Empirical income shortfall at every threshold

A household reports normalized income Y between zero and one. Its contribution
to the shortfall below threshold t is the positive part of t − Y. The mean
shortfall is the integral of the income CDF up to t. We establish a uniform
limit for the centered sample shortfall curve, allowing atoms in the income
distribution. This separate illustration uses the interval theorem directly.
-/

@[expose] public section
noncomputable section
namespace MathEconLib.Examples.Econometrics.IncomeShortfall

open MeasureTheory ProbabilityTheory Filter Set
open MathEconLib.Statistics.EmpiricalProcess

local notation "I" => Set.Icc (0 : ℝ) 1

/-- One observation produces the loss at every candidate threshold. -/
def gap (y : I) : C(I, ℝ) :=
  ⟨fun t => max 0 (t.val - y.val), by fun_prop⟩

theorem gap_continuous : Continuous gap := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : I × I => max 0 (p.2.val - p.1.val))
  fun_prop

theorem gap_bound (y : I) : ‖gap y‖ ≤ 1 := by
  rw [← dist_zero_right, ContinuousMap.dist_le zero_le_one]
  intro t
  change dist (max 0 (t.val - y.val)) (0 : ℝ) ≤ 1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one ((sub_le_self _ y.property.1).trans t.property.2)

theorem gap_increment (y s t : I) : ‖gap y s - gap y t‖ ≤ dist s t := by
  change ‖max 0 (s.val - y.val) - max 0 (t.val - y.val)‖ ≤ dist s.val t.val
  rw [Real.norm_eq_abs, Real.dist_eq]
  exact (abs_max_sub_max_le_max _ _ _ _).trans (by simp)

variable {Ω : Type*} [MeasurableSpace Ω] (Y : ℕ → Ω → I) (μ : Measure Ω)
  [IsProbabilityMeasure μ]

/-- A distribution-free sampling condition for this example. The limiting
covariance still depends on the distribution of the observed outcome. -/
theorem gap_clt (hi : iIndepFun Y μ) (hd : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) :
    ∃ Q : ProbabilityMeasure C(I, ℝ),
      TendstoInDistribution (empirical (fun i => gap ∘ Y i) μ) atTop id
        (fun _ => μ) (Q : Measure C(I, ℝ)) ∧
      ∀ L : C(I, ℝ) →L[ℝ] ℝ, Q.map L = projectedGaussian (fun i => gap ∘ Y i) μ L := by
  have hm := gap_continuous.measurable
  have hLp : MemLp (gap ∘ Y 0) 2 μ := MemLp.of_bound
    (hm.comp_aemeasurable (hd 0).aemeasurable_fst).aestronglyMeasurable 1
    (ae_of_all μ fun ω => gap_bound _)
  apply empirical_clt_interval_of_envelope _ μ hLp
    (hi.comp (fun _ => gap) (fun _ => hm)) (fun i => (hd i).comp hm)
    (memLp_const (1 : ℝ))
  intro s t
  exact ae_of_all μ fun ω => by simpa using gap_increment (Y 0 ω) s t

end MathEconLib.Examples.Econometrics.IncomeShortfall
