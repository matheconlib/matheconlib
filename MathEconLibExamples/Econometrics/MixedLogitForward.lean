/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.MixedLogitGMM

/-!
# Joint continuity of normalized forward shares

Almost-everywhere continuity of tastes in the parameter gives joint continuity of
population shares in the parameter and closed-simplex attractions. Each individual
share lies in `[0,1]`, providing domination without moment assumptions. The parameter
set need not be compact; compactness may be imposed separately by a consumer.
-/

@[expose] public section

namespace MathEconLib.Examples.Econometrics.MixedLogitForward

open MeasureTheory Set
open MathEconLib.Choice.Stochastic.MixedLogit
open MathEconLib.Examples.Econometrics.MixedLogitGMM
open scoped BigOperators

variable {Θ M J T : Type*} [MetricSpace Θ] [Fintype J] [MeasurableSpace T]

/-- Joint forward-share continuity, including all faces of the closed simplex. -/
theorem mixedShare_continuousOn (D : DemandModel Θ M J T) (K : Set Θ) (m : M)
    (hcontinuous : ∀ᵐ t ∂D.law, ∀ j,
      ContinuousOn (fun θ => D.tastes θ m t j) K) :
    ContinuousOn (fun p : Θ × (Option J → ℝ) =>
      mixedShare D.law (D.tastes p.1 m) p.2) (K ×ˢ simplex (Option J)) := by
  let := D.probability
  apply continuousOn_pi.mpr
  intro j
  change ContinuousOn (fun p : Θ × (Option J → ℝ) =>
    ∫ t, logit (fun k => Real.exp (D.tastes p.1 m t k)) p.2 j ∂D.law)
    (K ×ˢ simplex (Option J))
  apply continuousOn_of_dominated (bound := fun _ => (1 : ℝ))
  · intro p _
    exact logit_aestronglyMeasurable D.law (D.tastes p.1 m)
      (D.measurable p.1 m) p.2 j
  · intro p hp
    exact Filter.Eventually.of_forall fun t => by
      have hs := (logit_shareSystem (fun k => Real.exp_pos (D.tastes p.1 m t k))).maps hp.2
      rw [Real.norm_eq_abs, abs_of_nonneg (hs.1 j), ← hs.2]
      exact Finset.single_le_sum (fun k _ => hs.1 k) (Finset.mem_univ j)
  · exact integrable_const 1
  · filter_upwards [hcontinuous] with t ht
    have hw (k : Option J) : ContinuousOn
        (fun p : Θ × (Option J → ℝ) => Real.exp (D.tastes p.1 m t k) * p.2 k)
        (K ×ˢ simplex (Option J)) := by
      apply ContinuousOn.mul
      · exact Real.continuous_exp.comp_continuousOn ((ht k).comp continuous_fst.continuousOn
          (show MapsTo Prod.fst (K ×ˢ simplex (Option J)) K from fun p hp => hp.1))
      · exact ((continuous_apply k).comp continuous_snd).continuousOn
    exact (hw j).div (continuousOn_finsetSum _ fun k _ => hw k)
      (fun p hp => (logit_denom_pos (fun k => Real.exp_pos (D.tastes p.1 m t k)) hp.2).ne')

end MathEconLib.Examples.Econometrics.MixedLogitForward
