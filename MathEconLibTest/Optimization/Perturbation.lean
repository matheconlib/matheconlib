/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-!
# Perturbation bounds through the public import

The last test separates Lagrangian maximality on the original feasible set from
maximality on a domain that also contains the newly feasible point.
-/

open MathEconLib.Optimization

namespace MathEconLibTest.Optimization.Perturbation

section Pins

variable {X I J : Type*} [Fintype I] [Fintype J] (P : ConstrainedProgram X I J)
  {lam : I → ℝ} {mu : J → ℝ} {D : Set X} {B : ℝ}

example (d : I → ℝ) (e : J → ℝ) {y : X}
    (hlam : ∀ i, 0 ≤ lam i) (hB : P.lagrangian lam mu y ≤ B)
    (hd : ∀ i, 0 ≤ P.ineq i y + d i) (he : ∀ j, P.eq j y + e j = 0) :
    P.objective y ≤ B + (∑ i, lam i * d i) + ∑ j, mu j * e j :=
  P.objective_le_of_perturbation d e hlam hB hd he

example (hne : D.Nonempty) :
    (∀ (d : I → ℝ) (e : J → ℝ) (y : X), y ∈ D →
      (∀ i, 0 ≤ P.ineq i y + d i) → (∀ j, P.eq j y + e j = 0) →
      P.objective y ≤ B + (∑ i, lam i * d i) + ∑ j, mu j * e j) ↔
    (∀ i, 0 ≤ lam i) ∧ ∀ y ∈ D, P.lagrangian lam mu y ≤ B :=
  P.perturbation_bound_iff hne

example {x : X} (hx : x ∈ P.feasible) (hxD : x ∈ D) :
    (∀ (d : I → ℝ) (e : J → ℝ) (y : X), y ∈ D →
      (∀ i, 0 ≤ P.ineq i y + d i) → (∀ j, P.eq j y + e j = 0) →
      P.objective y ≤ P.objective x + (∑ i, lam i * d i) + ∑ j, mu j * e j) ↔
    (∀ i, 0 ≤ lam i) ∧ (∀ i, lam i * P.ineq i x = 0) ∧
      IsMaxOn (P.lagrangian lam mu) D x :=
  P.perturbation_bound_iff_isMaxOn hx hxD

end Pins

-- Maximize output subject to a zero cap. Price zero works on the old feasible set.
-- Raising the cap by one makes output one feasible, violating the zero-price bound.
-- Price one works on the entire line for every signed change.
example :
    let capped : ConstrainedProgram ℝ Unit Empty :=
      ⟨id, fun _ y ↦ -y, Empty.elim⟩
    IsMaxOn (capped.lagrangian (fun _ ↦ 0) Empty.elim) capped.feasible 0 ∧
    (0 ≤ capped.ineq () 1 + 1 ∧ capped.objective 0 + 0 * 1 < capped.objective 1) ∧
    ∀ d y : ℝ, 0 ≤ capped.ineq () y + d → y ≤ d := by
  intro capped
  refine ⟨?_, by simp [capped], ?_⟩
  · intro y hy
    simpa [ConstrainedProgram.lagrangian, capped] using hy.1 ()
  · intro d y hy
    have hx : (0 : ℝ) ∈ capped.feasible := ⟨by simp [capped], fun j ↦ j.elim⟩
    have h := (capped.perturbation_bound_iff_isMaxOn (lam := fun _ ↦ 1)
      (mu := Empty.elim) hx (Set.mem_univ _)).mpr
      ⟨fun _ ↦ zero_le_one, by simp [capped],
        fun z _ ↦ by simp [ConstrainedProgram.lagrangian, capped]⟩
      (fun _ ↦ d) Empty.elim y (Set.mem_univ _) (fun _ ↦ hy) (fun j ↦ j.elim)
    simpa [capped] using h

end MathEconLibTest.Optimization.Perturbation
