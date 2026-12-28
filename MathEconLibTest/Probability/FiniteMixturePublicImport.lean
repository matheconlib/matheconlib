/-
Copyright (c) 2026 Victor H. Aguiar, Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar, Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.AffineObservation
import Mathlib.Tactic.NormNum

/-!
# Shared lotteries and affine observations through the public import

The expectation statements cover arbitrary real modules. A single lottery witnesses every
coordinate equation, and the attained score formulation permits an empty type dictionary.
-/

open MathEconLib.Probability

variable {T J E F : Type*} [Fintype T] [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F]

example (v : T → E) (p : E) :
    (∃ μ : FinDist T, μ.expect v = p) ↔ p ∈ convexHull ℝ (Set.range v) :=
  FinDist.exists_expect_eq_iff_mem_convexHull v p

example (v : T → J → ℝ) (p : J → ℝ) :
    (∃ μ : FinDist T, ∀ j, p j = ∑ t, μ.pmf t * v t j) ↔ ∃ μ : FinDist T, μ.expect v = p :=
  FiniteMixture.isMixture_iff_exists_expect_eq v p

example [Fintype J] (v : T → J → ℝ) (p : J → ℝ) :
    FiniteMixture.IsMixture v p ↔ ∀ w, ∃ t, dotProduct w p ≤ dotProduct w (v t) :=
  FiniteMixture.isMixture_iff_forall_exists_dot_ge v p

example (f : E →ᵃ[ℝ] F) (v : T → E) (μ : FinDist T) :
    f (μ.expect v) = μ.expect (f ∘ v) := FinDist.map_expect f μ v

example (f : E →ᵃ[ℝ] F) (v : T → E) (y : F) :
    (∃ μ : FinDist T, μ.expect (f ∘ v) = y) ↔
      ∃ x, (∃ μ : FinDist T, μ.expect v = x) ∧ f x = y :=
  FinDist.exists_expect_comp_eq_iff f v y

/-- The finite-mixture expectation identity is available for vector-valued payoffs. -/
example {B V : Type*} [Fintype B] [AddCommMonoid V] [Module ℝ V]
    (weights : FinDist T) (beliefs : T → FinDist B) (f : B → V) :
    (FinDist.finMixture weights beliefs).expect f =
      weights.expect (fun t ↦ (beliefs t).expect f) :=
  FinDist.expect_finMixture weights beliefs f

/-- Selecting a single component reduces the mixture expectation to that component. -/
example {B : Type*} [Fintype B] [DecidableEq T]
    (t : T) (beliefs : T → FinDist B) (f : B → E) :
    (FinDist.finMixture (FinDist.pure t) beliefs).expect f =
      (beliefs t).expect f := by
  rw [FinDist.expect_finMixture, FinDist.expect_pure]

/-- In a deterministic two-state flip, next-state value is the current expectation
of the value at the opposite state. -/
example (weights : FinDist Bool) (v : Bool → ℝ) :
    (FinDist.finMixture weights (fun b ↦ FinDist.pure (!b))).expect v =
      weights.expect (fun b ↦ v (!b)) := by
  rw [FinDist.expect_finMixture]
  simp only [FinDist.expect_pure]

/-- A genuinely stochastic two-state transition: initially each state has probability one half;
true remains true, while false moves to true with probability one half. The next-state reward
is four at true and zero at false, so its expectation is three. -/
example :
    (FinDist.finMixture
      (FinDist.mixture ⟨1 / 2, by constructor <;> norm_num⟩
        (FinDist.pure true) (FinDist.pure false))
      (fun b ↦ if b then FinDist.pure true else
        FinDist.mixture ⟨1 / 2, by constructor <;> norm_num⟩
          (FinDist.pure true) (FinDist.pure false))).expect
      (fun b ↦ if b then (4 : ℝ) else 0) = 3 := by
  norm_num [FinDist.expect_finMixture, FinDist.expect_mixture, FinDist.expect_pure]

/-- A uniform payoff approximation remains valid after taking an expectation. -/
example (d : FinDist T) (f g : T → ℝ) (C : ℝ)
    (h : ∀ a, |f a - g a| ≤ C) :
    |d.expect f - d.expect g| ≤ C :=
  d.abs_expect_sub_le_of_forall f g h

/-- Point-mass expectation makes the uniform bound sharp, even for negative payoffs. -/
example :
    |(FinDist.pure true).expect (fun _ : Bool ↦ (-2 : ℝ)) -
      (FinDist.pure true).expect (fun _ : Bool ↦ 1)| = 3 := by
  rw [FinDist.expect_const, FinDist.expect_const]
  norm_num
