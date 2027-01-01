/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IsLUB

/-!
# Tightness by compact approximation

A different compact approximating set can be used at each precision. A countable
error budget turns these bounds into a single compact set of high probability.
The statement does not require the approximating random variables to live on the
same space, or the laws to be a sequence.
-/

@[expose] public section
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal

namespace MathEconLib.Statistics.EmpiricalProcess

/-- Uniform approximation in probability by compact sets implies tightness.
At each precision a high-probability set `S` lies near the corresponding compact set.
No measurability assumption on `S` is needed. -/
theorem tight_of_compact_approximation {E : Type*} [MetricSpace E] [CompleteSpace E]
    [MeasurableSpace E] {P : Set (Measure E)}
    (h : ∀ r : ℝ, 0 < r → ∀ η : ℝ≥0, 0 < η → ∃ S K : Set E, IsCompact K ∧
      (∀ x ∈ S, ∃ y ∈ K, dist x y ≤ r) ∧ ∀ μ ∈ P, μ Sᶜ ≤ η) :
    IsTightMeasureSet P := by
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  obtain ⟨η, hη, hsum⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' ℕ
  obtain ⟨u, -, hu, hu0⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose S K hK hnear hmass using fun n => h (u n) (hu n) (η n) (hη n)
  have hb : TotallyBounded (⋂ n, S n) := by
    apply Metric.totallyBounded_iff.mpr
    intro δ hδ
    obtain ⟨n, hn⟩ := (hu0.eventually_lt_const (half_pos hδ)).exists
    obtain ⟨T, hT, hcov⟩ := Metric.totallyBounded_iff.mp (hK n).totallyBounded _ (half_pos hδ)
    refine ⟨T, hT, ?_⟩
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hnear n x (mem_iInter.mp hx n)
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp (hcov hy)
    refine mem_iUnion₂.mpr ⟨z, hz, mem_ball.mpr ?_⟩
    exact (dist_triangle x y z).trans_lt
      ((add_lt_add (hxy.trans_lt hn) (mem_ball.mp hyz)).trans_eq (add_halves δ))
  refine ⟨closure (⋂ n, S n), hb.closure.isCompact_of_isClosed isClosed_closure, ?_⟩
  intro μ hμ
  refine (measure_mono (compl_subset_compl.mpr subset_closure)).trans ?_
  rw [compl_iInter]
  exact (measure_iUnion_le _).trans ((tsum_le_tsum fun n => hmass n μ hμ).trans hsum.le)

end MathEconLib.Statistics.EmpiricalProcess
