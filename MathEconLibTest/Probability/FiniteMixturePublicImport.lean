/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Probability.FinDist.AffineObservation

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
