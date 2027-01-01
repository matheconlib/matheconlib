/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.MixedLogitForward
public import MathEconLibExamples.Econometrics.MixedLogitContinuity
public import MathEconLibExamples.Econometrics.MixedLogitLimit
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Continuous demand moments and interpolation radii

Almost-everywhere continuous tastes imply continuous recovered utilities and finite
fixed linear combinations of those utilities. On a compact feasible set, positive
node radii give uniform coordinate errors at most `1/(n+1)`. Choosing three nodes
within those radii therefore gives convergent interpolated least-squares minimizers,
provided the exact minimizer is unique and global optimization errors vanish.
The fixed moment weights may encode a supplied projection and weighting factor.
-/

@[expose] public section

namespace MathEconLib.Examples.Econometrics.MixedLogitDemandLimit

open MeasureTheory Filter
open MixedLogitGMM MixedLogitLimit
open scoped BigOperators Topology

variable {Θ M J T ι : Type*} [MetricSpace Θ] [Fintype M] [Fintype J]
  [Fintype ι] [MeasurableSpace T]

/-- Fixed linear combinations of recovered inside utilities. -/
noncomputable def demandMoment (D : DemandModel Θ M J T)
    (z : ι → M × J → ℝ) (θ : Θ) (i : ι) : ℝ :=
  ∑ p, z i p * D.insideUtility θ p

omit [Fintype ι] in
/-- Almost-everywhere continuous tastes suffice for continuity of each moment. -/
theorem demandMoment_continuousOn (D : DemandModel Θ M J T) (z : ι → M × J → ℝ)
    (K : Set Θ) (h : ∀ m, ∀ᵐ t ∂D.law, ∀ j,
      ContinuousOn (fun θ => D.tastes θ m t j) K) (i : ι) :
    ContinuousOn (fun θ => demandMoment D z θ i) K := by
  apply continuousOn_finsetSum
  intro p _
  apply ContinuousOn.const_mul
  exact (continuous_apply (some p.2)).comp_continuousOn
    (D.utility_continuousOn p.1 K (MixedLogitForward.mixedShare_continuousOn D K p.1 (h p.1)))

omit [Fintype ι] in
/-- A common positive radius at every order controls all finite moment coordinates.
Nodes must remain in the feasible set. No smoothness rate is asserted. -/
theorem exists_node_radii [Finite ι] (D : DemandModel Θ M J T) (z : ι → M × J → ℝ)
    {K : Set Θ} (hK : IsCompact K) (h : ∀ m, ∀ᵐ t ∂D.law, ∀ j,
      ContinuousOn (fun θ => D.tastes θ m t j) K) :
    ∃ r : ℕ → ℝ, (∀ n, 0 < r n) ∧ ∀ n, ∀ x ∈ K, ∀ y ∈ K,
      dist y x < r n → ∀ i,
        |demandMoment D z y i - demandMoment D z x i| ≤ 1 / ((n : ℝ) + 1) := by
  let := Fintype.ofFinite ι
  have hc : ContinuousOn (demandMoment D z) K :=
    continuousOn_pi.mpr (demandMoment_continuousOn D z K h)
  have hu := Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hc)
  have hp (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) :=
    one_div_pos.mpr (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  choose r hr hb using fun (n : ℕ) => hu (1 / ((n : ℝ) + 1)) (hp n)
  refine ⟨r, hr, ?_⟩
  intro n x hx y hy hd i
  exact (show |demandMoment D z y i - demandMoment D z x i| ≤
      dist (demandMoment D z y) (demandMoment D z x) from
    (Real.dist_eq _ _).symm ▸ dist_le_pi_dist _ _ i).trans (hb n y hy x hx hd).le

/-- Three feasible nodes within the chosen radii yield convergent global approximate
minimizers of the interpolated moment sum of squares. -/
theorem demand_interpolation_minimizers_tendsto
    (D : DemandModel Θ M J T) (z : ι → M × J → ℝ) {K : Set Θ} (hK : IsCompact K)
    (h : ∀ m, ∀ᵐ t ∂D.law, ∀ j, ContinuousOn (fun θ => D.tastes θ m t j) K) :
    ∃ r : ℕ → ℝ, (∀ n, 0 < r n) ∧
    ∀ (a b c : ℕ → Θ → Θ) (u : ℕ → Θ → ℝ) (τ : ℕ → ℝ) (xn : ℕ → Θ)
      (xstar : Θ),
      (∀ n x, x ∈ K → a n x ∈ K ∧ dist (a n x) x < r n) →
      (∀ n x, x ∈ K → b n x ∈ K ∧ dist (b n x) x < r n) →
      (∀ n x, x ∈ K → c n x ∈ K ∧ dist (c n x) x < r n) →
      (∀ n x, x ∈ K → 0 ≤ u n x ∧ u n x ≤ 1) →
      Tendsto τ atTop (𝓝 0) → (∀ n, xn n ∈ K) → xstar ∈ K →
      (∀ x ∈ K, (∑ i, demandMoment D z xstar i ^ 2) ≤ ∑ i, demandMoment D z x i ^ 2) →
      (∀ x ∈ K, (∑ i, demandMoment D z x i ^ 2) =
        (∑ i, demandMoment D z xstar i ^ 2) → x = xstar) →
      (let q := fun n x i => MixedLogitInterpolation.interpolate
        (demandMoment D z (a n x) i) (demandMoment D z (b n x) i)
        (demandMoment D z (c n x) i) (u n x)
       ∀ n x, x ∈ K → (∑ i, q n (xn n) i ^ 2) ≤ (∑ i, q n x i ^ 2) + τ n) →
      Tendsto xn atTop (𝓝 xstar) := by
  obtain ⟨r, hr, hb⟩ := exists_node_radii D z hK h
  refine ⟨r, hr, ?_⟩
  intro a b c u τ xn xstar ha hbm hc hu hτ hxn hstar hmin hunique hopt
  apply interpolated_leastSquares_minimizers_tendsto hK (demandMoment D z)
    (demandMoment_continuousOn D z K h)
    (fun n x => demandMoment D z (a n x)) (fun n x => demandMoment D z (b n x))
    (fun n x => demandMoment D z (c n x)) u (fun n => 1 / ((n : ℝ) + 1)) τ hu
    _ tendsto_one_div_add_atTop_nhds_zero_nat hτ xn hxn hstar hmin hunique hopt
  intro n x hx i
  exact ⟨hb n x hx _ (ha n x hx).1 (ha n x hx).2 i,
    hb n x hx _ (hbm n x hx).1 (hbm n x hx).2 i,
    hb n x hx _ (hc n x hx).1 (hc n x hx).2 i⟩

end MathEconLib.Examples.Econometrics.MixedLogitDemandLimit
