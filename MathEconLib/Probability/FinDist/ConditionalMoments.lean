/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Probability.FinDist.ConditionalProjection
public import MathEconLib.Probability.FinDist.Moments
import Mathlib.Tactic.Ring

/-!
# Total covariance and total variance

Decompose population covariance into variation of predictions and average within-report
covariance. Only positive-mass reports constrain predictions. The conditional laws use the
original population on null cells. This choice has no effect on the averages.

Based on the finite coarsening identity of Yuanhongde Wang (#2014) and the scalar moments
of Sven Hardy Benson and Bo Cowgill (#1594).
-/

@[expose] public section

namespace MathEconLib.Probability.FinDist

variable {Ω G : Type*} [Fintype Ω] [DecidableEq G]
  {d : FinDist Ω} {g : Ω → G} {X Y : Ω → ℝ} {m n : G → ℝ}

/-- The law of total covariance, with predictions represented on the original population. -/
theorem IsFiberMean.total_covariance (hm : d.IsFiberMean g X m) (hn : d.IsFiberMean g Y n) :
    d.covariance X Y = d.covariance (m ∘ g) (n ∘ g) +
      d.expect (fun i ↦ (d.conditionalOnOrSelf {j | g j = g i}).covariance X Y) := by
  have hp := d.isFiberMean_conditionalOnOrSelf g (X * Y)
  have mean {f : Ω → ℝ} {a : G → ℝ} (ha : d.IsFiberMean g f a) :
      d.expect f = d.expect (a ∘ g) := by
    simpa only [one_mul, Function.comp_def] using ha.expect_mul_eq (fun _ ↦ 1)
  have pair {a b : G → ℝ} (ha : d.IsFiberMean g X a) (hb : d.IsFiberMean g Y b) :
      d.expect ((a ∘ g) * (b ∘ g)) = d.expect (fun i ↦ n (g i) * X i) := by
    simp only [Function.comp_def, Pi.mul_def]
    rw [← hb.expect_mul_eq a, hn.expect_mul_eq a]
    simpa only [mul_comm] using (ha.expect_mul_eq n).symm
  have hpair := pair (d.isFiberMean_conditionalOnOrSelf g X)
    (d.isFiberMean_conditionalOnOrSelf g Y)
  simp only [Function.comp_def, Pi.mul_def] at hpair
  simp only [covariance_apply, expect_sub]
  have hxy := mean hp
  simp only [Function.comp_def] at hxy
  rw [hpair, mean hm, mean hn, hxy, pair hm hn]
  simp only [Function.comp_def]
  ring

/-- The law of total variance, including constant predictions and null cells. -/
theorem IsFiberMean.total_variance (hm : d.IsFiberMean g X m) :
    d.variance X = d.variance (m ∘ g) +
      d.expect (fun i ↦ (d.conditionalOnOrSelf {j | g j = g i}).variance X) :=
  hm.total_covariance hm

end MathEconLib.Probability.FinDist
