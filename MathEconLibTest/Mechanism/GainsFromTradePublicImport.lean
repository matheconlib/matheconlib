/-
Copyright (c) 2026 Bradford Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bradford Cowgill
-/
module

import MathEconLib

/-!
# Public-import checks for first-best gains from trade
-/

open MathEconLib MathEconLib.BilateralTrade MeasureTheory ProbabilityTheory

namespace MathEconLibTest.Mechanism.GainsFromTradePublicImport

variable {D : ValueDistribution} {m v : ℝ}

example : firstBestGains D v = ∫ c, max (v - c) 0 ∂(D : Measure ℝ) := rfl

example (hD : ∀ᵐ c ∂(D : Measure ℝ), m ≤ c) :
    Integrable (fun c ↦ max (v - c) 0) (D : Measure ℝ) :=
  integrable_firstBestGains_integrand hD v

example (hD : ∀ᵐ c ∂(D : Measure ℝ), m ≤ c) (hmv : m ≤ v) :
    firstBestGains D v = ∫ t in m..v, cdf (D : Measure ℝ) t :=
  firstBestGains_eq_integral_cdf hD hmv

-- A point mass at the lower endpoint contributes the entire interval length.
example (hmv : m ≤ v) :
    (∫ t in m..v, cdf (Measure.dirac m) t) = v - m := by
  let D : ValueDistribution := ⟨Measure.dirac m, inferInstance⟩
  have hD : ∀ᵐ c ∂(D : Measure ℝ), m ≤ c := by
    change ∀ᵐ c ∂(Measure.dirac m), m ≤ c
    simp
  change (∫ t in m..v, cdf (D : Measure ℝ) t) = _
  rw [← firstBestGains_eq_integral_cdf hD hmv]
  change (∫ c, max (v - c) 0 ∂(Measure.dirac m)) = _
  rw [integral_dirac, max_eq_left (sub_nonneg.mpr hmv)]

end MathEconLibTest.Mechanism.GainsFromTradePublicImport
