/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Exact payoff slack through the public import

The overlapping pair of laws proposed in #804 (a point mass and a half-half mixture) tests
the nonzero translation of the payoff interval and the effect of a payoff below its upper
endpoint. Public pins retain the general finite type.
-/

set_option linter.privateModule false

open MathEconLib.Probability BigOperators

variable {α : Type*} [Fintype α]

example (p q : FinDist α) (f : α → ℝ) (l u : ℝ) :
    p.tv q * (u - l) - (p.expect f - q.expect f) =
      ∑ x, if q.pmf x ≤ p.pmf x then (p.pmf x - q.pmf x) * (u - f x)
        else (q.pmf x - p.pmf x) * (f x - l) :=
  p.tv_mul_sub_expect_sub_eq q f l u

example (p q : FinDist α) (f : α → ℝ) (l u : ℝ)
    (hl : ∀ x, l ≤ f x) (hu : ∀ x, f x ≤ u) :
    p.expect f - q.expect f = p.tv q * (u - l) ↔
      (∀ x, q.pmf x < p.pmf x → f x = u) ∧
      (∀ x, p.pmf x < q.pmf x → f x = l) :=
  p.expect_sub_eq_tv_mul_iff q f l u hl hu

example (p q : FinDist α) (l u : ℝ) (h : l ≤ u) :
    ∃ f : α → ℝ, (∀ x, l ≤ f x) ∧ (∀ x, f x ≤ u) ∧
      p.expect f - q.expect f = p.tv q * (u - l) :=
  p.exists_expect_sub_eq_tv_mul q l u h

private noncomputable def halfMixture : FinDist (Fin 2) :=
  FinDist.mixture ⟨1 / 2, by norm_num⟩ (FinDist.pure 0) (FinDist.pure 1)

private lemma halfMixture_pmf (x : Fin 2) : halfMixture.pmf x = 1 / 2 := by
  rw [halfMixture, FinDist.mixture_pmf]
  fin_cases x <;> norm_num [FinDist.pure_pmf]

private lemma halfMixture_apply (x : Fin 2) : halfMixture x = 1 / 2 := halfMixture_pmf x

private lemma tv_pure_halfMixture : (FinDist.pure (0 : Fin 2)).tv halfMixture = 1 / 2 := by
  rw [FinDist.tv, Fin.sum_univ_two]
  norm_num [halfMixture_apply, FinDist.pure_pmf]

/-- Overlap and a translated payoff interval attain exactly the TV certificate. -/
example :
    let f : Fin 2 → ℝ := fun x ↦ if x = 0 then 3 else 1
    (FinDist.pure 0).expect f - halfMixture.expect f = 1 := by
  dsimp only
  have h := (FinDist.pure (0 : Fin 2)).expect_sub_eq_tv_mul_iff halfMixture
    (fun x ↦ if x = 0 then 3 else 1) 1 3
    (by intro x; fin_cases x <;> norm_num)
    (by intro x; fin_cases x <;> norm_num)
  have he := h.mpr ⟨fun x hx ↦ by
      fin_cases x
      · norm_num
      · norm_num [halfMixture_apply, FinDist.pure_pmf] at hx,
    fun x hx ↦ by
      fin_cases x
      · norm_num [halfMixture_apply, FinDist.pure_pmf] at hx
      · norm_num⟩
  rw [tv_pure_halfMixture] at he
  norm_num at he
  exact he

/-- A payoff one unit below the upper endpoint leaves exactly half a unit of slack. -/
example :
    let f : Fin 2 → ℝ := fun x ↦ if x = 0 then 2 else 1
    (FinDist.pure 0).tv halfMixture * (3 - 1) -
      ((FinDist.pure 0).expect f - halfMixture.expect f) = 1 / 2 := by
  dsimp only
  rw [FinDist.tv_mul_sub_expect_sub_eq _ _ _ 1 3, Fin.sum_univ_two]
  norm_num [halfMixture_apply, FinDist.pure_pmf]
