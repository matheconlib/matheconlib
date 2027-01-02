/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.Basic
public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Tactic.Linarith

/-!
# Convexifying a finite menu with one resource constraint

For an indivisible plan the residual must be nonnegative. A lottery need only have
nonnegative expected residual. The gain from this relaxation equals the smallest slack
in a common Lagrangian upper bound over **all** plans. Both extrema are attained.

The proof compares each over-budget plan to its cheapest supporting feasible alternative
in terms of the crossing price. At the largest such price a feasible and an over-budget
plan tie and dominate the menu. Mixing them exhausts expected capacity. If no over-budget
plan improves profit, a point mass and price zero suffice.
-/

public section

namespace MathEconLib.Optimization.ConstrainedProgram

open MathEconLib.Probability

variable {X : Type*}

private theorem crossing [Finite X] (f g : X → ℝ) {x : X} (hx : 0 ≤ g x)
    (hopt : ∀ i, 0 ≤ g i → f i ≤ f x) (hbetter : ∃ j, f x < f j) :
    ∃ i j : X, ∃ p : ℝ, 0 ≤ g i ∧ g j < 0 ∧ 0 ≤ p ∧
      f i + p * g i = f j + p * g j ∧ ∀ k, f k + p * g k ≤ f j + p * g j := by
  classical
  let := Fintype.ofFinite X
  obtain ⟨b, hb⟩ := hbetter
  have hgb : g b < 0 := lt_of_not_ge fun h ↦ hb.not_ge (hopt b h)
  let A := Finset.univ.filter fun i ↦ 0 ≤ g i
  let B := Finset.univ.filter fun j ↦ g j < 0
  let s := fun i j ↦ (f j - f i) / (g i - g j)
  have ha : A.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  have hmin (j : X) := Finset.exists_min_image A (fun i ↦ s i j) ha
  choose a am amin using hmin
  have ag (j : X) : 0 ≤ g (a j) := (Finset.mem_filter.mp (am j)).2
  have bm : b ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgb⟩
  obtain ⟨j, jm, hj⟩ := Finset.exists_max_image B (fun k ↦ s (a k) k) ⟨b, bm⟩
  have gj : g j < 0 := (Finset.mem_filter.mp jm).2
  let p := s (a j) j
  have hp : 0 ≤ p := le_trans
    (div_nonneg (sub_nonneg.mpr ((hopt _ (ag b)).trans hb.le))
      (sub_nonneg.mpr (hgb.le.trans (ag b)))) (hj b bm)
  have eq : f (a j) + p * g (a j) = f j + p * g j := by
    have he : p * (g (a j) - g j) = f j - f (a j) :=
      div_mul_cancel₀ _ (sub_pos.mpr (gj.trans_le (ag j))).ne'
    linarith
  have low (i : X) (hi : 0 ≤ g i) : f i + p * g i ≤ f j + p * g j := by
    have h : p ≤ s i j := amin j i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    have := (le_div_iff₀ (sub_pos.mpr (gj.trans_le hi))).mp h
    linarith
  refine ⟨a j, j, p, ag j, gj, hp, eq, fun k ↦ ?_⟩
  by_cases hk : 0 ≤ g k
  · exact low k hk
  have gk := lt_of_not_ge hk
  have h : s (a k) k ≤ p := hj k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, gk⟩)
  have := (div_le_iff₀ (sub_pos.mpr (gk.trans_le (ag k)))).mp h
  linarith [low (a k) (ag k)]

variable [Fintype X] (P : ConstrainedProgram X Unit Empty)

/-- Every nonnegative price that bounds the whole menu also bounds every lottery
feasible in expectation. No feasibility of individual draws is required. -/
theorem expect_le_of_menu_bound (d : FinDist X) (hd : 0 ≤ d.expect (P.ineq ()))
    {p v : ℝ} (hp : 0 ≤ p) (h : ∀ y, P.lagrangian (fun _ ↦ p) Empty.elim y ≤ v) :
    d.expect P.objective ≤ v := by
  have h' := d.expect_mono (P.objective + p • P.ineq ()) (fun _ ↦ v) (by
    intro y
    simpa [lagrangian] using h y)
  rw [FinDist.expect_add, FinDist.expect_smul, smul_eq_mul, FinDist.expect_const] at h'
  exact (le_add_of_nonneg_right (mul_nonneg hp hd)).trans h'

/-- An optimal lottery can be chosen on two plans, with a nonnegative price attaining
its value as a uniform upper bound on the original menu. -/
theorem exists_menu_certificate [DecidableEq X] {x : X} (hx : x ∈ P.solutions) :
    ∃ i j : X, ∃ t : unitInterval, ∃ p : ℝ,
      let d := FinDist.mixture t (FinDist.pure i) (FinDist.pure j)
      0 ≤ d.expect (P.ineq ()) ∧ 0 ≤ p ∧
        ∀ y, P.lagrangian (fun _ ↦ p) Empty.elim y ≤ d.expect P.objective := by
  rw [mem_solutions_iff] at hx
  by_cases hb : ∃ j, P.objective x < P.objective j
  · have opt (i : X) (hi : 0 ≤ P.ineq () i) : P.objective i ≤ P.objective x :=
      hx.2 (show i ∈ P.feasible from ⟨fun _ ↦ hi, fun e ↦ nomatch e⟩)
    obtain ⟨i, j, p, hi, hj, hp, he, hall⟩ :=
      crossing P.objective (P.ineq ()) (hx.1.1 ()) opt hb
    have hpos := sub_pos.mpr (hj.trans_le hi)
    let t : unitInterval := ⟨-P.ineq () j / (P.ineq () i - P.ineq () j),
      div_nonneg (neg_nonneg.mpr hj.le) hpos.le, (div_le_one hpos).mpr (by linarith)⟩
    have hz : (t : ℝ) * P.ineq () i + (1 - (t : ℝ)) * P.ineq () j = 0 := by
      have h : (t : ℝ) * (P.ineq () i - P.ineq () j) = -P.ineq () j :=
        div_mul_cancel₀ _ hpos.ne'
      linarith
    refine ⟨i, j, t, p, ?_, hp, fun y ↦ ?_⟩
    · simpa only [FinDist.expect_mixture, FinDist.expect_pure, smul_eq_mul] using hz.ge
    · simp only [FinDist.expect_mixture, FinDist.expect_pure, smul_eq_mul, lagrangian,
        Finset.univ_unique, Finset.sum_singleton, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      linarith only [hall y, congrArg (fun z : ℝ ↦ (t : ℝ) * z) he,
        congrArg (fun z : ℝ ↦ p * z) hz]
  · push Not at hb
    refine ⟨x, x, 1, 0, ?_, le_rfl, fun y ↦ ?_⟩
    · simpa [FinDist.expect_mixture, FinDist.expect_pure] using hx.1.1 ()
    · simpa [FinDist.expect_mixture, FinDist.expect_pure, lagrangian] using hb y

/-- The maximal gain from enforcing the constraint only on average equals the
least slack in a common nonnegative-price bound above deterministic optimal value.
Both extrema are attained, including when every feasible plan binds. -/
theorem finite_menu_gap {x : X} (hx : x ∈ P.solutions) :
    ∃ δ : ℝ, IsGreatest {z | ∃ d : FinDist X, 0 ≤ d.expect (P.ineq ()) ∧
        z = d.expect P.objective - P.objective x} δ ∧
      IsLeast {ε | ∃ p : ℝ, 0 ≤ p ∧ ∀ y,
        P.lagrangian (fun _ ↦ p) Empty.elim y ≤ P.objective x + ε} δ := by
  classical
  obtain ⟨i, j, t, p, hd, hp, h⟩ := P.exists_menu_certificate hx
  let d := FinDist.mixture t (FinDist.pure i) (FinDist.pure j)
  refine ⟨d.expect P.objective - P.objective x, ⟨⟨d, hd, rfl⟩, ?_⟩,
    ⟨⟨p, hp, ?_⟩, ?_⟩⟩
  · rintro _ ⟨e, he, rfl⟩
    exact sub_le_sub (P.expect_le_of_menu_bound e he hp h) le_rfl
  · rw [add_sub_cancel]
    exact h
  · rintro ε ⟨q, hq, hbound⟩
    exact sub_le_iff_le_add'.mpr (P.expect_le_of_menu_bound d hd hq hbound)

/-- An exact supporting price exists precisely when randomization cannot improve
the optimal payoff under an expected resource constraint. -/
theorem menu_support_iff {x : X} (hx : x ∈ P.solutions) :
    (∃ p : ℝ, 0 ≤ p ∧ ∀ y, P.lagrangian (fun _ ↦ p) Empty.elim y ≤ P.objective x) ↔
      ∀ d : FinDist X, 0 ≤ d.expect (P.ineq ()) → d.expect P.objective ≤ P.objective x := by
  constructor
  · rintro ⟨p, hp, h⟩ d hd
    exact P.expect_le_of_menu_bound d hd hp h
  · intro h
    obtain ⟨_, ⟨⟨d, hd, rfl⟩, _⟩, ⟨⟨p, hp, hbound⟩, _⟩⟩ := P.finite_menu_gap hx
    rw [add_sub_cancel] at hbound
    exact ⟨p, hp, fun y ↦ (hbound y).trans (h d hd)⟩

end MathEconLib.Optimization.ConstrainedProgram
