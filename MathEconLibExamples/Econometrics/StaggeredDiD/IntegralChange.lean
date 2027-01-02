/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Econometrics.CausalInference.PotentialResponse
public import MathEconLib.Probability.FinDist.Measure
import Mathlib.Tactic.Abel

/-!
# Temporary one-group specialization for checking the client of #2142

This module belongs only to the integration base. Replace it with the shared
law-level identity before replaying the panel client on the library.
-/

@[expose] public section

open MeasureTheory MathEconLib.Probability
open MathEconLib.CausalInference (PotentialResponse)

namespace MathEconLib.Examples.Econometrics.StaggeredDiD

/-- The reference change and the change in effects are the two integrable terms. -/
theorem integral_change {Ω R : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Y₀ Y₁ : PotentialResponse R Ω ℝ) (G H : Ω → R) (x₀ x₁ : Ω → ℝ)
    (h₀ : x₀ =ᵐ[μ] Y₀.select G) (h₁ : x₁ =ᵐ[μ] Y₁.select G)
    (href : Integrable (fun i ↦ Y₁.select H i - Y₀.select H i) μ)
    (heff : Integrable (fun i ↦ (Y₁.select G i - Y₁.select H i) -
      (Y₀.select G i - Y₀.select H i)) μ) :
    ∫ i, (x₁ i - x₀ i) ∂μ =
      (∫ i, (Y₁.select H i - Y₀.select H i) ∂μ) +
      ∫ i, ((Y₁.select G i - Y₁.select H i) - (Y₀.select G i - Y₀.select H i)) ∂μ := by
  rw [← integral_add href heff]
  apply integral_congr_ae
  filter_upwards [h₀, h₁] with i hi₀ hi₁
  rw [hi₀, hi₁]
  abel

end MathEconLib.Examples.Econometrics.StaggeredDiD
