/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib
import Mathlib.Tactic.NormNum

/-!
# Exact expectation differences for finite laws

The public theorem gives both endpoints for overlapping laws. A concrete payoff
attains a nonzero interior value, and constant payoffs give only zero.
-/

open MathEconLib.Probability

variable {α : Type*} [Fintype α]

example (p q : FinDist α) (l u : ℝ) (h : l ≤ u) :
    (fun f : α → ℝ ↦ p.expect f - q.expect f) '' Set.Icc (fun _ ↦ l) (fun _ ↦ u) =
      Set.Icc (-(p.tv q * (u - l))) (p.tv q * (u - l)) :=
  p.image_expect_sub_Icc q l u h

private noncomputable def twoStateLaw (t : unitInterval) : FinDist (Fin 2) :=
  FinDist.mixture t (FinDist.pure 0) (FinDist.pure 1)

private noncomputable def p : FinDist (Fin 2) := twoStateLaw ⟨3 / 4, by constructor <;> norm_num⟩

private noncomputable def q : FinDist (Fin 2) := twoStateLaw ⟨1 / 4, by constructor <;> norm_num⟩

/-- Both laws put positive mass at both outcomes. The full payoff width is four. -/
example : (fun f : Fin 2 → ℝ ↦ p.expect f - q.expect f) ''
    Set.Icc (fun _ ↦ (-1 : ℝ)) (fun _ ↦ 3) = Set.Icc (-2) 2 := by
  have htv : p.tv q = 1 / 2 := by
    simp only [p, q, twoStateLaw, FinDist.tv, Fin.sum_univ_two, FinDist.mixture_pmf,
      FinDist.pure_pmf]
    norm_num
  rw [FinDist.image_expect_sub_Icc _ _ _ _ (by norm_num), htv]
  norm_num

/-- The indicator of the first outcome attains an interior difference. -/
example : (1 / 2 : ℝ) ∈ (fun f : Fin 2 → ℝ ↦ p.expect f - q.expect f) ''
    Set.Icc (fun _ ↦ (-1 : ℝ)) (fun _ ↦ 3) := by
  let f : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have hf (i : Fin 2) : (-1 : ℝ) ≤ f i ∧ f i ≤ 3 := by
    by_cases hi : i = 0 <;> norm_num [f, hi]
  refine ⟨f, ⟨fun i ↦ (hf i).1, fun i ↦ (hf i).2⟩, ?_⟩
  simp only [p, q, twoStateLaw, FinDist.expect_mixture, FinDist.expect_pure, smul_eq_mul, f]
  norm_num

example (p q : FinDist α) (t : ℝ) :
    (fun f : α → ℝ ↦ p.expect f - q.expect f) '' Set.Icc (fun _ ↦ t) (fun _ ↦ t) = {0} := by
  simpa only [sub_self, mul_zero, neg_zero, Set.Icc_self] using p.image_expect_sub_Icc q t t le_rfl
