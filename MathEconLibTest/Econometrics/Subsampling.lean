/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

import MathEconLibExamples.Econometrics.FairCoinSubsampling
import Mathlib.Tactic.NormNum

/-!
# Regression checks for the standalone subsampling API

The client imports the concrete fair-coin mean example. Neither choice of blocks needs
a parameter set, a criterion process, or a step-down algorithm.
-/

set_option linter.privateModule false

open MeasureTheory ProbabilityTheory Filter
open MathEconLib.Statistics MathEconLib.Statistics.Subsampling
open MathEconLib.Examples.Econometrics.SubsampleMean

namespace SubsamplingCompatibility

-- One arbitrary large outlier, two exact matches.
example (x : ℝ) (hx : 1 < x) :
    badFraction (fun _ : Fin 3 => 0) (fun i => if i = 0 then x else 0) 1 = 1 / 3 := by
  have h : 0 < x := lt_trans zero_lt_one hx
  simp only [badFraction, Fin.sum_univ_succ]
  norm_num [abs_of_pos h, hx]

-- Ties at zero keep the median fixed, regardless of the outlier's magnitude.
example (x : ℝ) (hx : 0 < x) :
    Quantile.empiricalCutoff (fun i : Fin 3 => if i = 0 then x else 0) (1 / 2) = 0 := by
  apply le_antisymm
  · apply Quantile.cutoff_le (Quantile.empiricalCDF_crossing_bddBelow _ (by norm_num))
    simp only [Quantile.empiricalCDF, Fin.sum_univ_succ]
    norm_num [not_le_of_gt hx]
  · apply Quantile.le_empirical_cutoff _ (by norm_num) (by norm_num)
    intro i
    split <;> first | exact hx.le | exact le_rfl

-- The same sample, scale, and coverage level can be used with either design.
example {Ω : Type*} [MeasurableSpace Ω] (P : Sample Ω ℝ)
    (hX : MemLp (P.X 0) 2 P.μ) (hv : 0 < Var[P.X 0; P.μ])
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ radius ∈
        ({centeredRadius P mean (fun k => Real.sqrt (k : ℝ)) n n.sqrt (19 / 20),
          partitionRadius P mean (fun k => Real.sqrt (k : ℝ)) n n.sqrt (19 / 20)} : Set (Ω → ℝ)),
      19 / 20 - ε ≤ P.μ.real {ω | |mean n (P.data n ω) - ∫ ω, P.X 0 ω ∂P.μ| ≤ radius ω} := by
  have hp : (0 : ℝ) < 19 / 20 := by norm_num
  have hp1 : (19 : ℝ) / 20 < 1 := by norm_num
  filter_upwards [mean_interval_coverage_of_pos P hX hv sqrt_blockRate hp hp1 ε hε,
    mean_partition_coverage P hX hv sqrt_blockRate hp hp1 ε hε] with n ha hd
  intro radius hr
  rcases hr with rfl | hr
  · exact ha
  · rw [Set.mem_singleton_iff] at hr
    exact hr.symm ▸ hd

-- The concrete witness is developed once in examples and exercised here.
example (ε : ℝ) (hε : 0 < ε) :=
  MathEconLib.Examples.Econometrics.FairCoinSubsampling.fair_interval_coverage ε hε

example (ε : ℝ) (hε : 0 < ε) :=
  MathEconLib.Examples.Econometrics.FairCoinSubsampling.fair_partition_coverage ε hε

end SubsamplingCompatibility
