/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Limits from tightness and convergence of linear projections

Tightness supplies a cluster law. Convergence of every continuous linear
projection identifies all cluster laws, so the entire sequence converges.
The prescribed real laws need not be Gaussian.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace MathEconLib.Statistics.EmpiricalProcess

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- A tight sequence whose continuous linear projections converge has a weak
limit with exactly those projected laws. -/
theorem exists_limit_of_tight_of_projections
    (P : ℕ → ProbabilityMeasure E)
    (laws : (E →L[ℝ] ℝ) → ProbabilityMeasure ℝ)
    (hT : IsTightMeasureSet (Set.range (fun n ↦ (P n : Measure E))))
    (hproj : ∀ L : E →L[ℝ] ℝ,
      Tendsto (fun n ↦ (P n).map L) atTop (𝓝 (laws L))) :
    ∃ Q : ProbabilityMeasure E,
      Tendsto P atTop (𝓝 Q) ∧ ∀ L : E →L[ℝ] ℝ, Q.map L = laws L := by
  have hcompact : IsCompact (closure (Set.range P)) := by
    apply isCompact_closure_of_isTightMeasureSet
    convert hT using 1
    ext μ
    simp
  have hmem : ∀ᶠ n in atTop, P n ∈ closure (Set.range P) :=
    Eventually.of_forall fun n ↦ subset_closure (mem_range_self n)
  have projected (Q : ProbabilityMeasure E) (hQ : MapClusterPt Q atTop P)
      (L : E →L[ℝ] ℝ) : Q.map L = laws L := by
    have hc := hQ.continuousAt_comp (ProbabilityMeasure.continuous_map L.continuous).continuousAt
    exact eq_of_nhds_neBot (hc.clusterPt.mono (hproj L)).neBot
  have unique (Q R : ProbabilityMeasure E)
      (hQ : MapClusterPt Q atTop P) (hR : MapClusterPt R atTop P) : Q = R := by
    apply ProbabilityMeasure.toMeasure_injective
    apply Measure.ext_of_charFunDual
    funext L
    rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one]
    have hmap : Q.map L = R.map L := (projected Q hQ L).trans (projected R hR L).symm
    exact congrArg (fun μ : ProbabilityMeasure ℝ ↦ charFun (μ : Measure ℝ) 1) hmap
  obtain ⟨Q, _, hQ⟩ := hcompact.exists_mapClusterPt (le_principal_iff.mpr hmem)
  exact ⟨Q, hcompact.tendsto_nhds_of_unique_mapClusterPt hmem
    (fun R _ hR ↦ unique R Q hR hQ), projected Q hQ⟩

end MathEconLib.Statistics.EmpiricalProcess
