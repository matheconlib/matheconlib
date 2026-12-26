/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
public import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Sion
import Mathlib.Tactic.Ring

/-!
# Robust choices with finitely many scenarios

A planner minimizes the worst of finitely many convex losses. A single prior
certifies optimality by making every alternative's average loss at least as
large as the chosen plan's worst loss. This is a finite-scenario application of
Mathlib's Sion minimax theorem.
-/

@[expose] public section

namespace MathEconLib.Decision

open MathEconLib.Probability

variable {Θ E : Type*} [Fintype Θ] [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- A robust choice and a least-favorable distribution. The chosen plan's loss
in every scenario is bounded by the prior-average loss of every feasible plan. -/
theorem exists_leastFavorablePrior [Nonempty Θ] {X : Set E}
    (hne : X.Nonempty) (hc : Convex ℝ X) (hk : IsCompact X)
    (loss : Θ → E → ℝ) (hcont : ∀ t, Continuous (loss t))
    (hconv : ∀ t, ConvexOn ℝ X (loss t)) :
    ∃ x ∈ X, ∃ π : FinDist Θ, ∀ y ∈ X, ∀ t, loss t x ≤ π.expect (fun s ↦ loss s y) := by
  let B : Set (Θ → ℝ) := {p | (∀ t, 0 ≤ p t) ∧ ∑ t, p t = 1}
  have nb : B.Nonempty := ⟨FinDist.uniform.pmf, (FinDist.uniform : FinDist Θ).property⟩
  have kb : IsCompact B :=
    isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace (FinDist Θ))
  have cb : Convex ℝ B := by
    intro p hp q hq a b ha hb hab
    constructor
    · intro t
      exact add_nonneg (mul_nonneg ha (hp.1 t)) (mul_nonneg hb (hq.1 t))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hp.2, hq.2, mul_one, hab]
  let f := fun (x : E) (p : Θ → ℝ) ↦ ∑ t, p t * loss t x
  have cv (p : Θ → ℝ) (hp : p ∈ B) : ConvexOn ℝ X (fun x ↦ f x p) := by
    refine ⟨hc, ?_⟩
    intro x hx y hy a b ha hb hab
    simp only [f, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro t _
    refine (mul_le_mul_of_nonneg_left ((hconv t).2 hx hy ha hb hab) (hp.1 t)).trans ?_
    simp only [smul_eq_mul]
    exact le_of_eq (by ring)
  have cc (x : E) : ConcaveOn ℝ B (f x) := by
    refine ⟨cb, ?_⟩
    intro p _ q _ a b _ _ _
    simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun _ _ ↦ le_of_eq (by ring)
  have cx (p : Θ → ℝ) : Continuous (fun x ↦ f x p) :=
    continuous_finsetSum _ fun t _ ↦ continuous_const.mul (hcont t)
  have cp (x : E) : Continuous (f x) :=
    continuous_finsetSum _ fun t _ ↦ (continuous_apply t).mul continuous_const
  obtain ⟨x, hx, p, hp, hs⟩ := Sion.exists_isSaddlePointOn (f := f)
    hne hc hk (fun p _ ↦ (cx p).continuousOn.lowerSemicontinuousOn)
    (fun p h ↦ (cv p h).quasiconvexOn) cb nb kb
    (fun x _ ↦ (cp x).continuousOn.upperSemicontinuousOn)
    (fun x _ ↦ (cc x).quasiconcaveOn)
  refine ⟨x, hx, ⟨p, hp⟩, ?_⟩
  intro y hy t
  classical
  have h := hs y hy (FinDist.pure t).pmf (FinDist.pure t).property
  change (FinDist.pure t).expect (fun s ↦ loss s x) ≤
    FinDist.expect (⟨p, hp⟩ : FinDist Θ) (fun s ↦ loss s y) at h
  rwa [FinDist.expect_pure] at h

end MathEconLib.Decision
