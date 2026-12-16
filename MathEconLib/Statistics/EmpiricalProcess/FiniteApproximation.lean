/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Mean-square finite-dimensional approximation

For a square-integrable observation in a separable real Hilbert space, a
finite-dimensional orthogonal projection can make the residual second moment
arbitrarily small. No choice of eigenbasis or eigenvalue decay is required.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Metric Topology Set TopologicalSpace

namespace MathEconLib.Statistics.EmpiricalProcess

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The error left by a finite-dimensional orthogonal projection. -/
def residual (V : Submodule ℝ H) [FiniteDimensional ℝ V] : H →L[ℝ] H :=
  ContinuousLinearMap.id ℝ H - V.starProjection

lemma norm_residual_le (V : Submodule ℝ H) [FiniteDimensional ℝ V]
    (x : H) {y : H} (hy : y ∈ V) : ‖residual V x‖ ≤ dist x y := by
  change ‖x - V.starProjection x‖ ≤ _
  rw [← dist_eq_norm, V.dist_starProjection_eq_infDist]
  exact infDist_le_dist_of_mem hy

/-- Finite-dimensional projections approximate any square-integrable random
element in mean square. The subspace can depend on the required accuracy. -/
theorem exists_finite_residual_lt [SecondCountableTopology H]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → H}
    (hX : MemLp X 2 μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (V : Submodule ℝ H) (_ : FiniteDimensional ℝ V),
      (∫ ω, ‖residual V (X ω)‖ ^ 2 ∂μ) < ε := by
  obtain ⟨d, hd⟩ := exists_dense_seq H
  let V (n : ℕ) := Submodule.span ℝ (d '' Iic n)
  have hv (n : ℕ) : FiniteDimensional ℝ (V n) :=
    FiniteDimensional.span_of_finite ℝ ((finite_Iic n).image d)
  have hlim (x : H) : Tendsto (fun n => ‖residual (V n) x‖) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro r hr
    obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp hd x r hr
    filter_upwards [eventually_ge_atTop k] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    exact (norm_residual_le (V n) x
      (Submodule.subset_span (show d k ∈ d '' Iic n from ⟨k, hn, rfl⟩))).trans_lt hk
  have hdom : Integrable (fun ω => ‖X ω‖ ^ 2) μ :=
    hX.norm.integrable_sq
  have ht : Tendsto (fun n => ∫ ω, ‖residual (V n) (X ω)‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero Ω ℝ (μ := μ)]
    refine tendsto_integral_of_dominated_convergence _ ?_ hdom ?_ ?_
    · intro n
      exact ((residual (V n)).continuous.comp_aestronglyMeasurable
        hX.aestronglyMeasurable).norm.pow _
    · intro n
      refine ae_of_all _ fun ω => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (by
        simpa using norm_residual_le (V n) (X ω) (V n).zero_mem) _
    · exact ae_of_all _ fun ω => by simpa using (hlim (X ω)).pow 2
  obtain ⟨n, hn⟩ := (ht.eventually_lt_const hε).exists
  exact ⟨V n, hv n, hn⟩

end MathEconLib.Statistics.EmpiricalProcess
