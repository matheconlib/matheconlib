/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Statistics.EmpiricalProcess.MeanSquare
public import MathEconLib.Statistics.EmpiricalProcess.IntervalGrid

/-!
# Functional CLT for an interval of moment functions

For the unit interval the dyadic grids discharge every geometric assumption.
The client checks a single-observation variance bound, or supplies an L²
Lipschitz envelope. The latter can be random and correlated with the path.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set

namespace MathEconLib.Statistics.EmpiricalProcess

local notation "I" => Set.Icc (0 : ℝ) 1
variable {Ω : Type*} [MeasurableSpace Ω]

/-- A single-observation variance bound on an interval yields a uniform-norm
limit. Every continuous linear contrast has its own identified Gaussian law. -/
theorem empirical_clt_interval
    (X : ℕ → Ω → C(I, ℝ)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hLp : MemLp (X 0) 2 μ) (hi : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    {B : ℝ} (hb : 0 ≤ B)
    (hv : ∀ s t, Var[fun ω => X 0 ω s - X 0 ω t; μ] ≤ B * dist s t ^ 2) :
    ∃ Q : ProbabilityMeasure C(I, ℝ),
      TendstoInDistribution (empirical X μ) atTop id (fun _ => μ) (Q : Measure C(I, ℝ)) ∧
      ∀ L : C(I, ℝ) →L[ℝ] ℝ, Q.map L = projectedGaussian X μ L := by
  obtain ⟨C, hC⟩ := dyadicGrid_energy
  exact empirical_clt_of_increment_variance X μ hLp hi hid hb hv dyadicGrid
    dyadicGrid_finite dyadicGrid_tendsto (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num) hC

/-- The envelope test needs no knowledge of the population mean or covariance. -/
theorem empirical_clt_interval_of_envelope
    (X : ℕ → Ω → C(I, ℝ)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hLp : MemLp (X 0) 2 μ) (hi : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    {D : Ω → ℝ} (hD : MemLp D 2 μ)
    (hl : ∀ s t, ∀ᵐ ω ∂μ, ‖X 0 ω s - X 0 ω t‖ ≤ D ω * dist s t) :
    ∃ Q : ProbabilityMeasure C(I, ℝ),
      TendstoInDistribution (empirical X μ) atTop id (fun _ => μ) (Q : Measure C(I, ℝ)) ∧
      ∀ L : C(I, ℝ) →L[ℝ] ℝ, Q.map L = projectedGaussian X μ L :=
  empirical_clt_interval X μ hLp hi hid (integral_nonneg fun ω => sq_nonneg (D ω))
    (variance_increment_of_envelope hLp hD hl)

end MathEconLib.Statistics.EmpiricalProcess
