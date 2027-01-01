/-
Copyright (c) 2027 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Comparison of finite product measures

If `c i • μ i ≤ ν i` for every `i`, then `(∏ i, c i) • Measure.pi μ ≤ Measure.pi ν`. The factors may
live on different spaces, and the constants may differ. Hence independent draws that need not be
identically distributed inherit a lower bound from a lower bound on each law. An example is a sample
from several strata, each contaminated at its own rate.

## Main statements

* `MeasureTheory.Measure.prod_smul_pi_le_pi`: the comparison with constants.
* `MeasureTheory.Measure.pi_mono`: a finite product of measures is monotone in its factors.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory.Measure

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  {μ ν : ∀ i, Measure (α i)} [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)]

/-- If each `ν i` puts at least the mass `c i • μ i` on every set, the product of the `ν i` puts at
least the product of the `c i` times the product of the `μ i` on every set. -/
theorem prod_smul_pi_le_pi {c : ι → ℝ≥0∞} (h : ∀ i, c i • μ i ≤ ν i) :
    (∏ i, c i) • Measure.pi μ ≤ Measure.pi ν := by
  let ρ : OuterMeasure (∀ i, α i) := .pi fun i ↦ (ν i).toOuterMeasure
  -- on measurable sets the product of the `ν i` is the outer measure `ρ`
  have hρ : Measure.pi ν = ρ.toMeasure (pi_caratheodory ν) := by
    refine pi_eq fun s hs ↦ ?_
    rw [toMeasure_apply _ _ (.univ_pi hs)]
    refine le_antisymm (OuterMeasure.pi_pi_le _ _) ?_
    have : (Measure.pi ν).toOuterMeasure ≤ ρ :=
      OuterMeasure.le_pi.mpr fun t _ ↦ (pi_pi _ t).le
    simpa using this (univ.pi s)
  have hle : ((∏ i, c i) • Measure.pi μ).toOuterMeasure ≤ ρ := by
    refine OuterMeasure.le_pi.mpr fun s _ ↦ ?_
    calc
      (∏ i, c i) * Measure.pi μ (univ.pi s) = ∏ i, c i * μ i (s i) := by
        rw [pi_pi, Finset.prod_mul_distrib]
      _ ≤ ∏ i, ν i (s i) := Finset.prod_le_prod fun i _ ↦ h i (s i)
  refine le_iff.mpr fun A hA ↦ ?_
  rw [hρ, toMeasure_apply _ _ hA]
  exact hle A

/-- A finite product of measures is monotone in its factors. -/
theorem pi_mono (h : ∀ i, μ i ≤ ν i) : Measure.pi μ ≤ Measure.pi ν := by
  simpa using prod_smul_pi_le_pi (c := fun _ ↦ 1) (by simpa using h)

end MeasureTheory.Measure
