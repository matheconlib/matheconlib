/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.DiDConfidence
public import MathEconLibExamples.Econometrics.StaggeredDiD.SensitivityBand
import Mathlib.Tactic.Ring

/-!
# Simultaneous sampling uncertainty for sensitivity bands

A joint error bound for arbitrary random sampling radii gives simultaneous
control of sensitivity-band failures. Cluster or subsampling methods can supply
this bound; their method-specific calibration requires separate justification.
Marginal sub-Gaussian bounds under one common sampling law give one such bound by
a union bound. Comparisons may share observations and need not be independent.
The variance proxies and error allocations in this construction are fixed inputs.

On this one event, every population sensitivity band is contained in its sample
band after adding the sampling radii. The guarantee is simultaneous over all
sensitivity budgets; budgets may therefore be inspected after seeing the sample.
The sensitivity assumptions themselves and the marginal MGF bounds require
separate justification. An empty sample band rejects compatibility only with the
stated sampling error allowance; it is not a logical contradiction in the data.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MathEconLib.Examples.Econometrics.StaggeredDiD.Sensitivity

variable {C Ξ : Type*}

/-- Simultaneous errors bounded by `r` imply band inclusion for every budget. -/
theorem sample_band_covers {d dHat r : C → ℝ}
    (h : ∀ c, |dHat c - d c| ≤ r c) (δ : C → ℝ) :
    band d δ ⊆ band dHat (fun c ↦ δ c + r c) := by
  intro θ hθ c
  calc
    |dHat c - θ| = |(dHat c - d c) + (d c - θ)| := by congr 1; ring
    _ ≤ |dHat c - d c| + |d c - θ| := abs_add_le _ _
    _ ≤ r c + δ c := add_le_add (h c) (hθ c)
    _ = δ c + r c := add_comm _ _

/-- On the simultaneous error event, an empty inflated sample band entails an
empty population band for the same budget. -/
theorem sample_empty_imp_population_empty {d dHat r : C → ℝ}
    (h : ∀ c, |dHat c - d c| ≤ r c) (δ : C → ℝ)
    (he : band dHat (fun c ↦ δ c + r c) = ∅) : band d δ = ∅ := by
  apply Set.eq_empty_of_subset_empty
  simpa only [he] using sample_band_covers h δ

/-- A positive inflated sample band certifies positivity of every compatible
population effect on the same simultaneous error event. -/
theorem positive_of_sample_band {d dHat r : C → ℝ}
    (h : ∀ c, |dHat c - d c| ≤ r c) (δ : C → ℝ)
    (hs : band dHat (fun c ↦ δ c + r c) ⊆ Set.Ioi 0)
    {θ : ℝ} (hθ : θ ∈ band d δ) : 0 < θ :=
  hs (sample_band_covers h δ hθ)

/-- A negative inflated sample band certifies negativity on the same event. -/
theorem negative_of_sample_band {d dHat r : C → ℝ}
    (h : ∀ c, |dHat c - d c| ≤ r c) (δ : C → ℝ)
    (hs : band dHat (fun c ↦ δ c + r c) ⊆ Set.Iio 0)
    {θ : ℝ} (hθ : θ ∈ band d δ) : θ < 0 :=
  hs (sample_band_covers h δ hθ)

/-- Band inclusion fails for some control-specific sensitivity budget exactly
when some sampling error exceeds its possibly random radius. The converse uses
the unrestricted choice of control-specific budgets: a failed comparison `c`
has witness `δ j = |d j - d c|`, which is nonnegative for every control. -/
theorem simultaneous_band_failure_event_eq
    {X : C → Ξ → ℝ} {d : C → ℝ} {r : C → Ξ → ℝ} :
    {z | ∃ δ : C → ℝ,
      ¬ band d δ ⊆ band (fun c ↦ X c z) (fun c ↦ δ c + r c z)} =
      {z | ∃ c, r c z < |X c z - d c|} := by
  ext z
  constructor
  · intro hz
    by_contra hn
    have hg : ∀ c, |X c z - d c| ≤ r c z := by
      simpa only [Set.mem_ofPred_eq, not_exists, not_lt] using hn
    obtain ⟨δ, hδ⟩ := hz
    exact hδ (sample_band_covers hg δ)
  · rintro ⟨c, hc⟩
    refine ⟨fun j ↦ |d j - d c|, ?_⟩
    intro hsub
    have hmem : d c ∈ band d (fun j ↦ |d j - d c|) := fun _ ↦ le_rfl
    have hle := hsub hmem c
    exact (not_le_of_gt hc) (by simpa only [sub_self, abs_zero, zero_add] using hle)

/-- Any joint error bound for possibly random radii controls failed band
inclusion simultaneously over every sensitivity budget. The two failure events
are equal, so no finiteness or measurability assumptions are needed beyond a
measurable space. For a probability law, this is an outer-probability guarantee.
Establishing the joint bound for a particular calibration method is separate. -/
theorem simultaneous_band_failure_le_of_joint [MeasurableSpace Ξ] {μ : Measure Ξ}
    {X : C → Ξ → ℝ} {d : C → ℝ} {r : C → Ξ → ℝ} {ε : ℝ}
    (hjoint : μ.real {z | ∃ c, r c z < |X c z - d c|} ≤ ε) :
    μ.real {z | ∃ δ : C → ℝ,
      ¬ band d δ ⊆ band (fun c ↦ X c z) (fun c ↦ δ c + r c z)} ≤ ε := by
  rw [simultaneous_band_failure_event_eq]
  exact hjoint

variable [Fintype C] [MeasurableSpace Ξ] {μ : Measure Ξ} [IsProbabilityMeasure μ]
variable {X : C → Ξ → ℝ} {d : C → ℝ} {v : C → ℝ≥0} {α : C → ℝ}

/-- Bonferroni error control with arbitrary dependence among comparisons. -/
theorem simultaneous_noncoverage_le
    (h : ∀ c, HasSubgaussianMGF (fun z ↦ X c z - d c) (v c) μ)
    (hα : ∀ c, 0 < α c) (hα' : ∀ c, α c < 1) :
    μ.real {z | ∃ c, radius (v c) (α c) < |X c z - d c|} ≤ ∑ c, α c := by
  have he : {z | ∃ c, radius (v c) (α c) < |X c z - d c|} =
      ⋃ c, {z | radius (v c) (α c) < |X c z - d c|} := by ext z; simp
  rw [he]
  exact (measureReal_iUnion_fintype_le _).trans
    (Finset.sum_le_sum fun c _ ↦ noncoverage_le (h c) (hα c) (hα' c))

/-- The measurable simultaneous error event has probability at least one minus
the sum of the preassigned marginal error allocations. -/
theorem simultaneous_coverage_ge
    (hm : ∀ c, Measurable (X c))
    (h : ∀ c, HasSubgaussianMGF (fun z ↦ X c z - d c) (v c) μ)
    (hα : ∀ c, 0 < α c) (hα' : ∀ c, α c < 1) :
    1 - ∑ c, α c ≤ μ.real {z | ∀ c, |X c z - d c| ≤ radius (v c) (α c)} := by
  have hm' : MeasurableSet {z | ∃ c, radius (v c) (α c) < |X c z - d c|} := by
    simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun c ↦
      measurableSet_lt measurable_const
        (continuous_abs.measurable.comp ((hm c).sub_const (d c)))
  have he : {z | ∀ c, |X c z - d c| ≤ radius (v c) (α c)} =
      {z | ∃ c, radius (v c) (α c) < |X c z - d c|}ᶜ := by ext z; simp
  rw [he, measureReal_compl hm', probReal_univ]
  linarith [simultaneous_noncoverage_le h hα hα']

/-- The outer probability of any failed band inclusion, over every sensitivity
budget simultaneously, is bounded by the sum of the marginal error allocations.
No measurability of this uncountable existential event is needed. -/
theorem simultaneous_band_failure_le
    (h : ∀ c, HasSubgaussianMGF (fun z ↦ X c z - d c) (v c) μ)
    (hα : ∀ c, 0 < α c) (hα' : ∀ c, α c < 1) :
    μ.real {z | ∃ δ : C → ℝ,
      ¬ band d δ ⊆ band (fun c ↦ X c z) (fun c ↦ δ c + radius (v c) (α c))} ≤
      ∑ c, α c :=
  simultaneous_band_failure_le_of_joint (simultaneous_noncoverage_le h hα hα')

end MathEconLib.Examples.Econometrics.StaggeredDiD.Sensitivity
