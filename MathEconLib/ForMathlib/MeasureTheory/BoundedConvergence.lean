/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathEconLib.ForMathlib.MeasureTheory.WeakStarConvergence
import MathEconLib.ForMathlib.Analysis.Convex.KreinSmulian
import MathEconLib.ForMathlib.MeasureTheory.L1Dual
import MathEconLib.ForMathlib.MeasureTheory.LpExponentInclusion
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Weak-star closed cones and bounded convergence

In `L∞` of a probability space, a convex cone is weak-star closed exactly when it
is closed under uniformly bounded almost sure limits. In the harder direction,
the unit slice can be separated in `L¹`. Use `L¹` duality twice, first to obtain
the separating test on the unit slice, then to pass from that slice to the cone.

## Reference

Freddy Delbaen (2011),
[Monetary Utility Functions](https://people.math.ethz.ch/~delbaen/ftp/preprints/Handai_final.pdf),
Section 2.6, Lemma 4. The cone case uses a single slice and the almost sure
subsequence criterion for convergence in probability.
-/

open Filter Set Metric
open scoped ENNReal Topology

namespace MeasureTheory

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Closure under almost sure limits of uniformly bounded sequences. -/
@[expose] public def Lp.ClosedUnderBoundedConvergence (K : Set (Lp ℝ ∞ P)) : Prop :=
  ∀ (u : ℕ → Lp ℝ ∞ P) (f : Lp ℝ ∞ P), (∀ n, u n ∈ K) →
    (∃ c : ℝ, ∀ n, ∀ᵐ ω ∂P, ‖u n ω‖ ≤ c) →
    (∀ᵐ ω ∂P, Tendsto (fun n ↦ u n ω) atTop (𝓝 (f ω))) → f ∈ K

private noncomputable abbrev toL1 : Lp ℝ ∞ P →ₗ[ℝ] Lp ℝ 1 P :=
  (Lp.toLpOfExponentLE le_top : Lp ℝ ∞ P →L[ℝ] Lp ℝ 1 P).toLinearMap

private lemma toL1_notMem_closure {K : Set (Lp ℝ ∞ P)}
    (hs : Lp.ClosedUnderBoundedConvergence K) {x : Lp ℝ ∞ P} (hx : x ∉ K) :
    toL1 x ∉ closure (toL1 '' (K ∩ closedBall 0 1)) := by
  intro h
  obtain ⟨v, hv, ht⟩ := mem_closure_iff_seq_limit.mp h
  choose u hu he using hv
  have hlim : Tendsto (fun n ↦ toL1 (u n)) atTop (𝓝 (toL1 x)) := by
    simpa only [he] using ht
  obtain ⟨s, _, hseq⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  refine hx (hs (fun n ↦ u (s n)) x (fun n ↦ (hu (s n)).1) ⟨1, fun n ↦ ?_⟩ hseq)
  have hn : ‖u (s n)‖ ≤ 1 := mem_closedBall_zero_iff.mp (hu (s n)).2
  have hb : ∀ᵐ ω ∂P, ‖u (s n) ω‖ ≤ ‖u (s n)‖ := by
    simpa only [Lp.norm_def, toReal_eLpNorm] using ae_le_lpNorm_exponent_top (Lp.memLp (u (s n)))
  exact hb.mono fun _ hω ↦ hω.trans hn

private lemma bound_polar {K : Set (Lp ℝ ∞ P)}
    (h0 : 0 ∈ K) (hc : Convex ℝ K) (hs : Lp.ClosedUnderBoundedConvergence K)
    (x : Lp ℝ ∞ P) (hx : x ∉ K) :
    ∃ z : Lp ℝ 1 P, (∀ y ∈ K, ‖y‖ ≤ 1 → Lp.integralPairing P y z ≤ 1) ∧
      1 < Lp.integralPairing P x z := by
  have hv := (hc.inter (convex_closedBall 0 1)).linear_image (toL1 (P := P))
  obtain ⟨F, a, hF, ha⟩ := geometric_hahn_banach_closed_point hv.closure
    isClosed_closure (toL1_notMem_closure hs hx)
  have ht (y : Lp ℝ ∞ P) (hy : y ∈ K) (hn : ‖y‖ ≤ 1) : F (toL1 y) < a :=
    hF _ (subset_closure ⟨y, ⟨hy, mem_closedBall_zero_iff.mpr hn⟩, rfl⟩)
  have hp : 0 < a := by simpa using ht 0 h0 (by simp)
  obtain ⟨v, _, he⟩ := Lp.exists_bounded_dual F
  have hm (y : Lp ℝ ∞ P) : Lp.integralPairing P y (toL1 v) = F (toL1 y) := by
    rw [Lp.integralPairing_apply, he]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ mul_comm (y ω) (v ω))
  refine ⟨a⁻¹ • toL1 v, fun y hy hn ↦ ?_, ?_⟩
  · rw [map_smul, smul_eq_mul, hm, inv_mul_le_iff₀ hp, mul_one]
    exact (ht y hy hn).le
  · rw [map_smul, smul_eq_mul, hm, lt_inv_mul_iff₀ hp, mul_one]
    exact ha

private lemma integralPairing_rep (F : Lp ℝ 1 P →L[ℝ] ℝ) :
    ∃ x : Lp ℝ ∞ P, ‖x‖ ≤ ‖F‖ ∧ ∀ z, Lp.integralPairing P x z = F z := by
  obtain ⟨x, hx, he⟩ := Lp.exists_bounded_dual F
  refine ⟨x, ?_, fun z ↦ by rw [Lp.integralPairing_apply, he]⟩
  simpa using Lp.norm_le_of_ae_bound (norm_nonneg F) hx

/-- A convex cone of bounded functions is weak-star closed exactly when it is
closed under uniformly bounded almost sure convergence. -/
public theorem Lp.weakStarClosure_eq_iff_closedUnderBoundedConvergence
    {K : Set (Lp ℝ ∞ P)} (h0 : 0 ∈ K) (hc : Convex ℝ K)
    (hm : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K) :
    Lp.weakStarClosure K = K ↔ Lp.ClosedUnderBoundedConvergence K := by
  constructor
  · rintro he u f hu ⟨c, hb⟩ ht
    exact he ▸ Lp.mem_weakStarClosure_of_bounded_convergence hu hb ht
  · intro hs
    have hv (x : Lp ℝ ∞ P) : Continuous (Lp.integralPairing P x) :=
      (((ContinuousLinearMap.mul ℝ ℝ).lpPairing P ∞ 1) x).continuous
    exact (WeakBilin.isClosed_of_unitSlice_separation (Lp.integralPairing P) K
      integralPairing_rep hm (bound_polar h0 hc hs) hv).closure_eq

end MeasureTheory
