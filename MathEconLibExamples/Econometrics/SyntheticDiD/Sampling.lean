/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.SyntheticDiD.Contrasts
public import MathEconLibExamples.Econometrics.StaggeredDiD.SensitivityWeights

/-!
# Transferring simultaneous cell bounds to synthetic difference in differences

The existing sensitivity-band results apply to donor/pre-period pairs. Bounds
on every pair imply bounds for every product of donor and time weights, including
weights chosen after seeing the sample. Fixed treated and post weights define
the cells. Pairwise population restrictions are assumptions stronger than good
synthetic-control fit. A supplied joint sampling bound is transferred here;
its calibration and the truth of the drift restrictions are separate obligations.
-/

@[expose] public noncomputable section

open MathEconLib.Probability MeasureTheory

namespace MathEconLib.Examples.Econometrics.SyntheticDiD

open MathEconLib.Examples.Econometrics.StaggeredDiD

variable {C I B A Ξ : Type*} [Fintype C] [Fintype I] [Fintype B] [Fintype A]

/-- Average a donor/pre-period cell function using product weights. -/
def cellAverage (ω : FinDist C) (l : FinDist B) (d : C × B → ℝ) : ℝ :=
  ω.expect (fun c ↦ l.expect (fun b ↦ d (c, b)))

omit [Fintype I] [Fintype A] in
lemma cellAverage_add (ω : FinDist C) (l : FinDist B) (d e : C × B → ℝ) :
    cellAverage ω l (fun j ↦ d j + e j) = cellAverage ω l d + cellAverage ω l e := by
  simp only [cellAverage, expect_add']

omit [Fintype I] [Fintype A] in
/-- All product-weight bounds are equivalent to the individual cell restrictions.
Point masses on the two axes recover each individual cell. -/
theorem mem_band_iff_all_product_weights {θ : ℝ} {d δ : C × B → ℝ} :
    θ ∈ Sensitivity.band d δ ↔
      ∀ (ω : FinDist C) (l : FinDist B),
        |cellAverage ω l d - θ| ≤ cellAverage ω l δ := by
  classical
  constructor
  · intro h ω l
    apply Sensitivity.mem_band_iff_all_weights.mp (w := ω)
    intro c
    exact Sensitivity.mem_band_iff_all_weights.mp (fun b ↦ h (c, b)) l
  · intro h j
    simpa only [cellAverage, FinDist.expect_pure] using
      h (FinDist.pure j.1) (FinDist.pure j.2)

/-- For a fixed time vector, the original one-axis sensitivity theorem is exactly
a statement about every donor-weighted SDID contrast. -/
theorem mem_unit_band_iff_all_weights (ν : FinDist I) (l : FinDist B) (π : FinDist A)
    (Y : Panel C I B A) (δ : C → ℝ) (θ : ℝ) :
    θ ∈ Sensitivity.band (unitPayoff ν l π Y) δ ↔
      ∀ ω : FinDist C, |contrast ω ν l π Y - θ| ≤ ω.expect δ := by
  simpa only [contrast_eq_unit] using
    (Sensitivity.mem_band_iff_all_weights (d := unitPayoff ν l π Y) (δ := δ) (θ := θ))

/-- A simultaneous cell error event controls the SDID contrast for any selected
weights. No measurability or independence of the selectors is needed. -/
theorem weighted_contrast_error_le (ν : FinDist I) (π : FinDist A)
    {X : Ξ → Panel C I B A} {d δ : C × B → ℝ} {r : C × B → Ξ → ℝ}
    (ω : Ξ → FinDist C) (l : Ξ → FinDist B) (z : Ξ) {θ : ℝ}
    (h : ∀ j, |cellPayoff ν π (X z) j - d j| ≤ r j z)
    (hθ : θ ∈ Sensitivity.band d δ) :
    |contrast (ω z) ν (l z) π (X z) - θ| ≤
      cellAverage (ω z) (l z) δ + cellAverage (ω z) (l z) (fun j ↦ r j z) := by
  have hs := mem_band_iff_all_product_weights.mp
    (Sensitivity.sample_band_covers h δ hθ) (ω z) (l z)
  rw [cellAverage_add] at hs
  simpa only [cellAverage, contrast_eq_cells] using hs

/-- A joint cell error bound controls any failure over all donor weights, time
weights, drift budgets and compatible targets simultaneously. This is an outer
probability statement and does not require measurability of the failure event. -/
theorem simultaneous_contrast_failure_le_of_joint [MeasurableSpace Ξ]
    {μ : Measure Ξ} [IsProbabilityMeasure μ] (ν : FinDist I) (π : FinDist A)
    {X : Ξ → Panel C I B A} {d : C × B → ℝ} {r : C × B → Ξ → ℝ} {ε : ℝ}
    (hjoint : μ.real {z | ∃ j, r j z < |cellPayoff ν π (X z) j - d j|} ≤ ε) :
    μ.real {z | ∃ (ω : FinDist C) (l : FinDist B) (δ : C × B → ℝ) (θ : ℝ),
      θ ∈ Sensitivity.band d δ ∧
        cellAverage ω l δ + cellAverage ω l (fun j ↦ r j z) <
          |contrast ω ν l π (X z) - θ|} ≤ ε := by
  have hset : {z | ∃ (ω : FinDist C) (l : FinDist B) (δ : C × B → ℝ) (θ : ℝ),
      θ ∈ Sensitivity.band d δ ∧
        cellAverage ω l δ + cellAverage ω l (fun j ↦ r j z) <
          |contrast ω ν l π (X z) - θ|} ⊆
      {z | ∃ δ : C × B → ℝ,
        ¬ Sensitivity.band d δ ⊆
          Sensitivity.band (fun j ↦ cellPayoff ν π (X z) j) (fun j ↦ δ j + r j z)} := by
    rintro z ⟨ω, l, δ, θ, hθ, hbad⟩
    refine ⟨δ, fun hsub ↦ ?_⟩
    have h := mem_band_iff_all_product_weights.mp (hsub hθ) ω l
    rw [cellAverage_add] at h
    apply (not_le_of_gt hbad)
    simpa only [cellAverage, contrast_eq_cells] using h
  exact (measureReal_mono hset).trans
    (Sensitivity.simultaneous_band_failure_le_of_joint hjoint)

end MathEconLib.Examples.Econometrics.SyntheticDiD
