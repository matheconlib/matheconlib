/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib
import Mathlib.Tactic.NormNum

/-!
# Linear measurement completion controls

One scalar probe is necessary and sufficient for a missing coordinate.
An interior probability law permits two opposite perturbations, but a boundary
law with total mass zero on the unobserved pair does not.
-/

set_option linter.privateModule false

open MathEconLib.Identification MathEconLib.Probability
open scoped BigOperators

private noncomputable def observed : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ

private noncomputable def target : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.snd ℝ ℝ ℝ

example : Module.finrank ℝ (target.comp observed.ker.subtype).range = 1 := by
  have h₁ : Module.finrank ℝ (target.comp observed.ker.subtype).range ≤ 1 :=
    (exists_linear_probes_iff observed target 1).mp
      ⟨LinearMap.pi (fun _ : Fin 1 => target), fun x _ hx => congrFun hx 0⟩
  have h₀ : ¬ Module.finrank ℝ (target.comp observed.ker.subtype).range ≤ 0 := by
    intro h
    obtain ⟨Q, hQ⟩ := (exists_linear_probes_iff observed target 0).mpr h
    have hz : Q (0, 1) = 0 := Subsingleton.elim _ _
    have hh := hQ (0, 1) (by simp [observed]) hz
    norm_num [target] at hh
  omega

private noncomputable def measured : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
  (LinearMap.proj (1 : Fin 3) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) + LinearMap.proj (2 : Fin 3)

private noncomputable def payoff : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (1 : Fin 3)

private noncomputable def direction : Fin 3 → ℝ := ![0, 1, -1]

private theorem direction_sum : (∑ i, direction i) = 0 := by
  norm_num [direction, Fin.sum_univ_succ]

private theorem direction_measured : measured direction = 0 := by
  norm_num [measured, direction]

private theorem direction_payoff : payoff direction ≠ 0 := by
  norm_num [payoff, direction]

example :
    ¬ IsPointIdentified Set.univ (fun q : FinDist (Fin 3) => measured q.pmf)
      (fun q => payoff q.pmf) (measured (FinDist.uniform (α := Fin 3)).pmf) := by
  rw [isPointIdentified_finDist_iff measured payoff FinDist.uniform (by
    intro i
    norm_num [FinDist.uniform_pmf])]
  intro h
  exact direction_payoff (h direction direction_sum direction_measured)

-- At the point mass on cell 0, the same kernel direction is not feasible locally.
example :
    IsPointIdentified Set.univ (fun q : FinDist (Fin 3) => measured q.pmf)
      (fun q => payoff q.pmf) 0 ∧
      ∃ d : Fin 3 → ℝ, (∑ i, d i) = 0 ∧ measured d = 0 ∧ payoff d ≠ 0 := by
  constructor
  · refine isPointIdentified_iff.mpr ⟨FinDist.pure 0, Set.mem_univ _, ?_, ?_⟩
    · norm_num [measured, FinDist.pure_pmf]
    · intro q _ hq
      simp only [measured, LinearMap.add_apply, LinearMap.proj_apply] at hq
      have h : q.pmf 1 = 0 := by linarith [q.nonneg 1, q.nonneg 2]
      simpa [payoff, FinDist.pure_pmf] using h
  · exact ⟨direction, direction_sum, direction_measured, direction_payoff⟩

-- All four public endpoints are exposed through the MathEconLib umbrella.
section PublicPins

variable {B Y V : Type*} [AddCommGroup B] [Module ℝ B] [Module.Finite ℝ B]
  [AddCommGroup Y] [Module ℝ Y] [AddCommGroup V] [Module ℝ V]

example (M : B →ₗ[ℝ] Y) (P : B →ₗ[ℝ] V) (n : ℕ) :
    (∃ Q : B →ₗ[ℝ] (Fin n → ℝ), ∀ x, M x = 0 → Q x = 0 → P x = 0) ↔
      Module.finrank ℝ (P.comp M.ker.subtype).range ≤ n :=
  exists_linear_probes_iff M P n

example (M : B →ₗ[ℝ] Y) (P : B →ₗ[ℝ] V) (n : ℕ) :
    (∃ Q : B →ₗ[ℝ] (Fin n → ℝ),
      ∀ x, IsPointIdentified Set.univ (M.prod Q) P ((M.prod Q) x)) ↔
      Module.finrank ℝ (P.comp M.ker.subtype).range ≤ n :=
  exists_identifying_probes_iff M P n

variable {α : Type*} [Fintype α]

example (M : (α → ℝ) →ₗ[ℝ] Y) (P : (α → ℝ) →ₗ[ℝ] ℝ)
    (p : FinDist α) (hp : ∀ i, 0 < p.pmf i)
    (d : α → ℝ) (hd : ∑ i, d i = 0) (hM : M d = 0) (hP : P d ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ pPlus pMinus : FinDist α,
      pPlus.pmf = p.pmf + ε • d ∧ pMinus.pmf = p.pmf - ε • d ∧
      M pPlus.pmf = M p.pmf ∧ M pMinus.pmf = M p.pmf ∧ P pPlus.pmf ≠ P pMinus.pmf :=
  exists_opposite_finDist_of_kernel_direction M P p hp d hd hM hP

example (M : (α → ℝ) →ₗ[ℝ] Y) (P : (α → ℝ) →ₗ[ℝ] ℝ)
    (p : FinDist α) (hp : ∀ i, 0 < p.pmf i) :
    IsPointIdentified Set.univ (fun q : FinDist α => M q.pmf)
      (fun q => P q.pmf) (M p.pmf) ↔
      ∀ d : α → ℝ, (∑ i, d i) = 0 → M d = 0 → P d = 0 :=
  isPointIdentified_finDist_iff M P p hp

end PublicPins
