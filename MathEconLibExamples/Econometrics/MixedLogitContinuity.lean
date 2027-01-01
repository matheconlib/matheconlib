/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.MixedLogitGMM
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Continuity of recovered mixed-logit utilities

Joint continuity of the forward map on parameters times the closed attraction
simplex implies continuity of the normalized inverse at fixed positive observed
shares. Compactness is needed only for the attraction simplex: the parameter
set can be arbitrary. The forward continuity premise must be established for
the model's tastes and probability law separately.
-/

@[expose] public section

namespace MathEconLib.Examples.Econometrics.MixedLogitGMM.DemandModel

open MeasureTheory MathEconLib.Choice.Stochastic.MixedLogit
open scoped BigOperators

variable {Θ M J T : Type*} [TopologicalSpace Θ] [Fintype J] [MeasurableSpace T]

private theorem simplex_compact : IsCompact (simplex (Option J)) := by
  have hc : IsClosed (simplex (Option J)) := by
    change IsClosed (Set.Ici (0 : Option J → ℝ) ∩ {x | ∑ j, x j = 1})
    exact isClosed_Ici.inter (isClosed_eq
      (continuous_finsetSum _ (fun j _ => continuous_apply j)) continuous_const)
  apply (isCompact_Icc : IsCompact (Set.Icc (0 : Option J → ℝ) 1)).of_isClosed_subset hc
  exact fun x hx => ⟨hx.1, (asFinDist x hx).pmf_le_one⟩

/-- Joint forward continuity implies continuity of the normalized utility inverse.
No compactness or metric assumption on the parameter set is required. -/
theorem utility_continuousOn (D : DemandModel Θ M J T) (m : M) (K : Set Θ)
    (hforward : ContinuousOn
      (fun p : Θ × (Option J → ℝ) => mixedShare D.law (D.tastes p.1 m) p.2)
      (K ×ˢ simplex (Option J))) :
    ContinuousOn (fun θ => D.utility θ m) K := by
  let := D.probability
  let S := simplex (Option J)
  let : CompactSpace S := isCompact_iff_compactSpace.mp simplex_compact
  let f : K → S := fun θ => ⟨attraction (D.utility θ.val m), attraction_mem_simplex _⟩
  let F : K × S → (Option J → ℝ) :=
    fun p => mixedShare D.law (D.tastes p.1.val m) p.2.val
  have hF : Continuous F := by
    apply hforward.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
    intro p
    exact ⟨p.1.property, p.2.property⟩
  have hfroot (θ : K) : F (θ, f θ) = (D.shares m).pmf := by
    exact (share_eq D.law (D.tastes θ.val m) (D.utility θ.val m)).symm.trans
      (D.utility_spec θ.val m).2
  have hgraph : f.graph = {p | F p = (D.shares m).pmf} := by
    ext p
    change f p.1 = p.2 ↔ F p = (D.shares m).pmf
    constructor
    · intro h
      change F (p.1, p.2) = (D.shares m).pmf
      rw [← h]
      exact hfroot p.1
    · intro h
      apply Subtype.ext
      exact (mixedShare_gains D.law (D.tastes p.1.val m)
        (D.measurable p.1.val m)).injOn (f p.1).property p.2.property
          ((hfroot p.1).trans h.symm)
  have hf : Continuous f := continuous_of_isClosed_graph
    (hgraph ▸ isClosed_eq hF continuous_const)
  have hattr : Continuous (fun θ : K => attraction (D.utility θ.val m)) :=
    continuous_subtype_val.comp hf
  have hu : Continuous (fun θ : K => logOdds none (attraction (D.utility θ.val m))) :=
    (logOdds_continuousOn none).comp_continuous hattr
      (fun θ => attraction_pos (D.utility θ.val m))
  apply continuousOn_iff_continuous_domRestrict.mpr
  convert hu using 1
  funext θ
  exact (logOdds_attraction_of_normalized none (D.utility θ.val m)
    (D.utility_spec θ.val m).1).symm

end MathEconLib.Examples.Econometrics.MixedLogitGMM.DemandModel
