/-
Copyright (c) 2026 Siyang Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Siyang Liu
-/
module

public import MathEconLib.ValueDistribution.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Integrability under bounded support

A real function continuous on a closed bounded interval is integrable against a probability law
carried by that interval. In particular, the identity function is integrable, so the law has a
finite mean.
-/

@[expose] public section

open MeasureTheory Set

namespace MathEconLib.ValueDistribution.IsSupportedOnInterval

variable {μ : ProbabilityMeasure ℝ} {a b : ℝ} {u : ℝ → ℝ}

/-- A function continuous on `[a, b]` is integrable against a law carried by `[a, b]`. Its values
outside the interval are unrestricted. -/
theorem integrable_of_continuousOn (hμ : IsSupportedOnInterval μ a b)
    (hu : ContinuousOn u (Icc a b)) : Integrable u (μ : Measure ℝ) := by
  have hint : IntegrableOn u (Icc a b) (μ : Measure ℝ) := hu.integrableOn_compact isCompact_Icc
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hμ] at hint

/-- A law carried by `[a, b]` has a mean. -/
theorem integrable_id (hμ : IsSupportedOnInterval μ a b) :
    Integrable (fun w : ℝ ↦ w) (μ : Measure ℝ) :=
  hμ.integrable_of_continuousOn continuousOn_id

end MathEconLib.ValueDistribution.IsSupportedOnInterval
