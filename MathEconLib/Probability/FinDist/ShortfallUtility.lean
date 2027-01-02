/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.ShortfallSlack
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith

/-!
# Shortfall slack as an attained utility gap

Normalize increasing, concave utility by a Lipschitz constant of one.
The largest expected utility advantage of the first lottery over the second
is exactly the least uniform excess shortfall of the second over the first.

For the upper bound give each lottery a new atom of mass one half.
On the second side it pays the lowest second payoff. On the first side it
pays that amount minus the slack. This restores exact dominance. The existing
utility theorem applies, and the Lipschitz bound prices the added atom.
A negative hinge at a first-lottery payoff attains equality.
-/

@[expose] public section

namespace MathEconLib.Probability.FinDist

open Finset

variable {α β : Type*} [Fintype α] [Fintype β]
  (d : FinDist α) (x : α → ℝ) (e : FinDist β) (y : β → ℝ)

/-- The shortfall slack bounds the reversal in normalized expected utility. -/
theorem utility_gap_le_shortfallSlack {u : ℝ → ℝ} (hu : Monotone u)
    (hc : ConcaveOn ℝ Set.univ u) (hl : LipschitzWith 1 u) :
    d.expect (u ∘ x) - e.expect (u ∘ y) ≤ shortfallSlack d x e y := by
  classical
  have : Nonempty β := ⟨e.exists_pmf_pos.choose⟩
  obtain ⟨j, _, hj⟩ := exists_min_image univ y univ_nonempty
  let δ := shortfallSlack d x e y
  have hd : 0 ≤ δ := shortfallSlack_nonneg d x e y
  let half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let X : Option α → ℝ := fun a ↦ a.elim (y j - δ) x
  let Y : Option β → ℝ := fun b ↦ b.elim (y j) y
  let D := mixture half (d.map some) (FinDist.pure none)
  let F := mixture half (e.map some) (FinDist.pure none)
  have dx (f : ℝ → ℝ) : D.expect (f ∘ X) =
      1 / 2 * d.expect (f ∘ x) + (1 - 1 / 2) * f (y j - δ) := by
    unfold D
    rw [expect_mixture, expect_map, expect_pure]
    rfl
  have fy (f : ℝ → ℝ) : F.expect (f ∘ Y) =
      1 / 2 * e.expect (f ∘ y) + (1 - 1 / 2) * f (y j) := by
    unfold F
    rw [expect_mixture, expect_map, expect_pure]
    rfl
  have hdom : IncreasingConcaveLE D X F Y := by
    intro t
    by_cases ht : t ≤ y j
    · have hz : (fun b ↦ max (t - Y b) 0) = fun _ ↦ (0 : ℝ) := by
        funext b
        apply max_eq_right
        apply sub_nonpos.mpr
        cases b with
        | none => exact ht
        | some b => exact ht.trans (hj b (mem_univ b))
      rw [hz, expect_const]
      exact D.expect_nonneg _ fun _ ↦ le_max_right _ _
    · let f := fun z ↦ max (t - z) 0
      change F.expect (f ∘ Y) ≤ D.expect (f ∘ X)
      rw [fy, dx]
      have h : e.expect (f ∘ y) ≤ d.expect (f ∘ x) + δ :=
        (shortfallSlack_le_iff d x e y δ).mp le_rfl t
      have h₁ : f (y j) = t - y j := max_eq_left (by linarith)
      have h₂ : f (y j - δ) = t - (y j - δ) := max_eq_left (by linarith)
      rw [h₁, h₂]
      linarith
  have h := increasingConcaveLE_iff_expect_le.mp hdom u hu hc
  rw [dx, fy] at h
  have hLip := hl.dist_le_mul (y j) (y j - δ)
  rw [Real.dist_eq, Real.dist_eq, sub_sub_cancel, abs_of_nonneg hd, NNReal.coe_one,
    one_mul] at hLip
  change _ ≤ δ
  linarith [le_abs_self (u (y j) - u (y j - δ))]

/-- The worst utility reversal is a maximum, attained even with independent atom types. -/
theorem shortfallSlack_isGreatest :
    IsGreatest {v : ℝ | ∃ u : ℝ → ℝ, Monotone u ∧ ConcaveOn ℝ Set.univ u ∧
      LipschitzWith 1 u ∧ d.expect (u ∘ x) - e.expect (u ∘ y) = v}
      (shortfallSlack d x e y) := by
  constructor
  · obtain ⟨i, hi⟩ := shortfallSlack_attained d x e y
    have hc : ConvexOn ℝ Set.univ (fun z : ℝ ↦ max (x i - z) 0) :=
      ((convexOn_const (x i) convex_univ).sub (concaveOn_id convex_univ)).sup
        (convexOn_const 0 convex_univ)
    refine ⟨fun z ↦ -max (x i - z) 0, fun a b hab ↦ neg_le_neg
      (max_le_max (by linarith) le_rfl), hc.neg, ?_, ?_⟩
    · apply LipschitzWith.of_dist_le_mul
      intro a b
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, neg_sub_neg]
      exact (abs_max_sub_max_le_abs _ _ _).trans_eq (by rw [sub_sub_sub_cancel_left])
    · rw [hi]
      simp only [expect_eq_sum, Function.comp_apply, smul_eq_mul, mul_neg, sum_neg_distrib]
      ring
  · rintro _ ⟨u, hu, hc, hl, rfl⟩
    exact utility_gap_le_shortfallSlack d x e y hu hc hl

/-- An error budget works for every normalized utility exactly when it works
at the first lottery's payoff knots. This includes negative proposed budgets. -/
theorem shortfall_knots_iff_utility_gap (ε : ℝ) :
    (∀ i, e.expect (fun b ↦ max (x i - y b) 0) ≤
      d.expect (fun a ↦ max (x i - x a) 0) + ε) ↔
    ∀ u : ℝ → ℝ, Monotone u → ConcaveOn ℝ Set.univ u → LipschitzWith 1 u →
      d.expect (u ∘ x) - e.expect (u ∘ y) ≤ ε := by
  rw [← shortfall_le_add_iff, ← shortfallSlack_le_iff]
  constructor
  · exact fun h _ hu hc hl ↦ (utility_gap_le_shortfallSlack d x e y hu hc hl).trans h
  · intro h
    obtain ⟨u, hu, hc, hl, he⟩ := (shortfallSlack_isGreatest d x e y).1
    exact he ▸ h u hu hc hl

end MathEconLib.Probability.FinDist
