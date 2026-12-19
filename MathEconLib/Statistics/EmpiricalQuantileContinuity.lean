/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module


public import MathEconLib.Statistics.EmpiricalQuantile
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith

/-!
# Stability and measurability of empirical quantiles

A coordinatewise error bound transfers to the quantile at the same level,
including at ties. The resulting Lipschitz bound also gives measurability.
-/

@[expose] public section
noncomputable section

namespace MathEconLib.Statistics.Quantile

variable {ι : Type*} [Fintype ι] [Nonempty ι] {p : ℝ}

/-- An upper bound on all score perturbations bounds the cutoff perturbation. -/
theorem empiricalCutoff_le_add {z w : ι → ℝ} {a : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (h : ∀ i, z i ≤ w i + a) : empiricalCutoff z p ≤ empiricalCutoff w p + a := by
  rw [← sub_le_iff_le_add]
  apply le_csInf (empiricalCDF_crossing_nonempty w hp1)
  intro x hx
  apply sub_le_iff_le_add.mpr
  apply cutoff_le (empiricalCDF_crossing_bddBelow z hp)
  refine le_trans hx ?_
  change empiricalCDF w x ≤ empiricalCDF z (x + a)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro i _
  split_ifs with hi hj
  · exact le_rfl
  · exact (hj ((h i).trans (add_le_add_left hi a))).elim
  · exact zero_le_one
  · exact le_rfl

/-- The lower empirical quantile is 1-Lipschitz in the sup norm. -/
theorem lipschitz_empiricalCutoff (hp : 0 < p) (hp1 : p ≤ 1) :
    LipschitzWith 1 (fun z : ι → ℝ => empiricalCutoff z p) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro z w
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
  have h (i : ι) : |z i - w i| ≤ dist z w := by
    rw [← Real.dist_eq]
    exact dist_le_pi_dist z w i
  have hu := empiricalCutoff_le_add (z := z) (w := w) (a := dist z w) hp hp1
    (fun i => by have := (abs_le.mp (h i)).2; linarith)
  have hl := empiricalCutoff_le_add (z := w) (w := z) (a := dist z w) hp hp1
    (fun i => by have := (abs_le.mp (h i)).1; linarith)
  constructor <;> linarith

/-- A cutoff computed from finitely many measurable scores is measurable. -/
theorem measurable_empiricalCutoff {Ω : Type*} [MeasurableSpace Ω] {z : Ω → ι → ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hz : ∀ i, Measurable fun ω => z ω i) :
    Measurable fun ω => empiricalCutoff (z ω) p :=
  (lipschitz_empiricalCutoff (ι := ι) hp hp1).continuous.measurable.comp
    (Measurable.of_eval hz)

end MathEconLib.Statistics.Quantile
