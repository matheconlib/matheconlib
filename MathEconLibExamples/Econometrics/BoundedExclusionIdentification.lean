/-
Copyright (c) 2026 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

public import MathEconLib.Identification
public import MathEconLibExamples.Econometrics.BoundedExclusion

/-!
# Bounded-exclusion slopes as an identified set

Fix the distribution, instrument, and regressor of the bounded-exclusion example.
The structural model supplies an intercept, a slope, and a residual function.
Admissibility requires the residual contrast to belong to a given set. Observing the outcome
function then leaves exactly the slopes in `BinaryInstrumentData.identifiedSlopesWith`.
The symmetric interval case recovers `BinaryInstrumentData.identifiedSlopes`.

This specializes the identification interface to Sven Hardy Benson's
`MathEconLibExamples.Econometrics.BoundedExclusion` (see its references).
-/

public section

open MathEconLib.Identification

namespace MathEconLib.Examples.Econometrics.BinaryInstrumentData

/-- Equality of the two representations for any admissible set of residual contrasts.
Both compatibility conditions are witnessed by the same residual. -/
theorem identifiedSlopesWith_eq_identifiedSet {Ω : Type*} [Fintype Ω]
    (D : BinaryInstrumentData Ω) (S : Set ℝ) :
    D.identifiedSlopesWith S =
      identifiedSet {m : ℝ × ℝ × (Ω → ℝ) | D.contrast m.2.2 ∈ S}
        (fun m ω ↦ m.1 + m.2.1 * D.regressor ω + m.2.2 ω) (fun m ↦ m.2.1) D.outcome := by
  ext β
  rw [mem_identifiedSet]
  constructor
  · rintro ⟨a, u, ho, hu⟩
    exact ⟨(a, β, u), hu, funext fun ω => (ho ω).symm, rfl⟩
  · rintro ⟨⟨a, b, u⟩, hu, ho, rfl⟩
    exact ⟨a, u, fun ω => (congrFun ho ω).symm, hu⟩

/-- Equality of the two representations for any bound and any first stage.
The compatible model must use the same residual for both restrictions. -/
theorem identifiedSlopes_eq_identifiedSet {Ω : Type*} [Fintype Ω]
    (D : BinaryInstrumentData Ω) (δ : ℝ) :
    D.identifiedSlopes δ =
      identifiedSet {m : ℝ × ℝ × (Ω → ℝ) | D.MeanExclusionWithin δ m.2.2}
        (fun m ω ↦ m.1 + m.2.1 * D.regressor ω + m.2.2 ω) (fun m ↦ m.2.1) D.outcome := by
  rw [D.identifiedSlopes_eq_identifiedSlopesWith_Icc]
  simpa only [MeanExclusionWithin, Set.mem_Icc, abs_le] using
    D.identifiedSlopesWith_eq_identifiedSet (Set.Icc (-δ) δ)

end MathEconLib.Examples.Econometrics.BinaryInstrumentData
