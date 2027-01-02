/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
public import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Sion

/-!
# One plan for many scenario targets

A planner can test a vector of targets by optimizing a weighted average for
each distribution of scenarios. Under compactness, convexity and concavity,
passing every test guarantees one plan meeting all targets simultaneously.
Without convexity, the two plans paying (2,0) and (0,2) pass every weighted
test for (1,1), although neither meets both targets.

The proof follows the use of Sion in Arthur Freitas Ramos's mixed minimax
development. Only the scenario side is a probability simplex.
-/

open MathEconLib.Probability

namespace MathEconLib.Optimization.ScenarioTargets

variable {S X : Type*} [Fintype S] [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
  [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]

private def laws (S : Type*) [Fintype S] : Set (S → ℝ) :=
  Set.range fun q : FinDist S ↦ q.val

private lemma convexLaws (S : Type*) [Fintype S] : Convex ℝ (laws S) := by
  rintro _ ⟨q, rfl⟩ _ ⟨r, rfl⟩ a b ha hb hab
  refine ⟨FinDist.mixture ⟨a, ha, by linarith⟩ q r, funext fun i ↦ ?_⟩
  have h : 1 - a = b := by linarith
  simpa [h] using FinDist.mixture_pmf ⟨a, ha, by linarith⟩ q r i

public section

variable {K : Set X} {u : S → X → ℝ}

/-- The same scenario law bounds the margin achievable at every alternative
target vector. At the original targets the bound is attained by a single plan. -/
theorem exists_margin_price [Nonempty S] (hne : K.Nonempty) (hc : Convex ℝ K)
    (hk : IsCompact K) (hu : ∀ s, ContinuousOn (u s) K)
    (ha : ∀ s, ConcaveOn ℝ K (u s)) (t : S → ℝ) :
    ∃ (x : X) (q : FinDist S) (v : ℝ), x ∈ K ∧
      (∀ s, t s + v ≤ u s x) ∧
      (∀ y ∈ K, q.expect (fun s ↦ u s y - t s) ≤ v) ∧
      ∀ (r : S → ℝ) (w : ℝ) (y : X), y ∈ K → (∀ s, r s + w ≤ u s y) →
        w ≤ v + q.expect (fun s ↦ t s - r s) := by
  classical
  let f := fun (q : S → ℝ) (x : X) ↦ ∑ s, q s * (u s x - t s)
  let L (x : X) : (S → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun q ↦ f q x
      map_add' := by intros; simp only [f, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intros
        simp only [f, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  have cf (q : S → ℝ) : ContinuousOn (f q) K := by
    exact continuousOn_finsetSum _ fun s _ ↦
      continuousOn_const.mul ((hu s).sub continuousOn_const)
  have cq (x : X) : Continuous (fun q ↦ f q x) := by unfold f; fun_prop
  have af (q) (hq : q ∈ laws S) : ConcaveOn ℝ K (f q) := by
    obtain ⟨d, rfl⟩ := hq
    refine ⟨hc, ?_⟩
    intro x hx y hy a b h₁ h₂ hab
    simp only [f, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro s _
    have h := (ha s).2 hx hy h₁ h₂ hab
    simp only [smul_eq_mul] at h
    have he : a * (u s x - t s) + b * (u s y - t s) ≤ u s (a • x + b • y) - t s := by
      linarith only [h, congrArg (fun c : ℝ ↦ c * t s) hab]
    rw [mul_left_comm a, mul_left_comm b, ← mul_add]
    exact mul_le_mul_of_nonneg_left he (d.nonneg s)
  obtain ⟨_, ⟨q, rfl⟩, x, hx, hs⟩ := Sion.exists_isSaddlePointOn (f := f)
    (show (laws S).Nonempty from ⟨_, FinDist.uniform, rfl⟩) (convexLaws S)
    (show IsCompact (laws S) from isCompact_range continuous_subtype_val)
    (fun x _ ↦ (cq x).lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun x _ ↦ ((L x).convexOn (convexLaws S)).quasiconvexOn)
    hc hne hk (fun q _ ↦ (cf q).upperSemicontinuousOn)
    (fun q hq ↦ (af q hq).quasiconcaveOn)
  have bound (y) (hy : y ∈ K) : q.expect (fun s ↦ u s y - t s) ≤ f q.val x := by
    simpa only [FinDist.expect_eq_sum, smul_eq_mul, FinDist.pmf, f] using
      hs _ ⟨q, rfl⟩ y hy
  refine ⟨x, q, f q.val x, hx, ?_, bound, ?_⟩
  · intro s
    have h : f q.val x ≤ (FinDist.pure s).expect (fun i ↦ u i x - t i) := by
      simpa only [FinDist.expect_eq_sum, smul_eq_mul, FinDist.pmf, f] using
        hs _ ⟨FinDist.pure s, rfl⟩ x hx
    rw [FinDist.expect_pure] at h
    linarith
  · intro r w y hy hw
    have h := q.expect_mono (fun _ ↦ w) (fun s ↦ u s y - r s)
      (fun s ↦ by linarith only [hw s])
    rw [FinDist.expect_const, FinDist.expect_sub] at h
    have hb := bound y hy
    rw [FinDist.expect_sub] at hb ⊢
    linarith

/-- Quantifier reversal for scenario feasibility. A different plan may be used
for each weighted test on the right. The left requires one common plan. -/
theorem feasible_iff_weighted [Nonempty S] (hne : K.Nonempty) (hc : Convex ℝ K)
    (hk : IsCompact K) (hu : ∀ s, ContinuousOn (u s) K)
    (ha : ∀ s, ConcaveOn ℝ K (u s)) (t : S → ℝ) :
    (∃ x ∈ K, ∀ s, t s ≤ u s x) ↔
      ∀ q : FinDist S, ∃ y ∈ K, q.expect t ≤ q.expect (fun s ↦ u s y) := by
  constructor
  · rintro ⟨x, hx, h⟩ q
    exact ⟨x, hx, q.expect_mono _ _ h⟩
  · intro h
    obtain ⟨x, q, v, hx, hv, hb, _⟩ := exists_margin_price hne hc hk hu ha t
    obtain ⟨y, hy, hq⟩ := h q
    have hle := hb y hy
    rw [FinDist.expect_sub] at hle
    exact ⟨x, hx, fun s ↦ (le_add_of_nonneg_right ((sub_nonneg.mpr hq).trans hle)).trans (hv s)⟩

omit [TopologicalSpace X] [AddCommGroup X] [Module ℝ X] [IsTopologicalAddGroup X]
    [ContinuousSMul ℝ X] in
/-- Every plan attaining the margin binds every positively priced scenario.
This test only uses the supplied bounds and needs no convexity. -/
theorem binding_of_pos (q : FinDist S) (t : S → ℝ) (x : X) (v : ℝ)
    (hx : ∀ s, t s + v ≤ u s x) (hb : q.expect (fun s ↦ u s x - t s) ≤ v)
    {i : S} (hi : 0 < q.pmf i) : u i x = t i + v := by
  have he := q.expect_mono (fun _ ↦ v) (fun s ↦ u s x - t s)
    (fun s ↦ by linarith only [hx s])
  rw [FinDist.expect_const] at he
  have hz : q.expect (fun s ↦ (u s x - t s) - v) = 0 := by
    rw [FinDist.expect_sub, FinDist.expect_const, le_antisymm hb he, sub_self]
  simp only [FinDist.expect_eq_sum, smul_eq_mul] at hz
  have hnonneg (s : S) (_ : s ∈ Finset.univ) :
      0 ≤ q.pmf s * (u s x - t s - v) :=
    mul_nonneg (q.nonneg s) (by linarith only [hx s])
  have h := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hz i (Finset.mem_univ i)
  linarith only [(mul_eq_zero.mp h).resolve_left hi.ne']

end

end MathEconLib.Optimization.ScenarioTargets
