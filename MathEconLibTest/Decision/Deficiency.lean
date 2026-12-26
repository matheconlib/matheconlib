/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib
import Mathlib.Tactic.NormNum

/-! Public signatures, exact binary loss, and a decoder fitted to a single state. -/

set_option linter.privateModule false

open MathEconLib.Decision MathEconLib.Probability

variable {Θ Y Z A : Type*} [Fintype Θ] [Nonempty Θ] [Fintype Y] [Nonempty Y]
  [Fintype Z] [Fintype A] [Nonempty A]

example (P : Θ → FinDist Y) (Q : Θ → FinDist Z) :
    ∃ K : Z → FinDist Y, (∀ t, rowError P Q K t ≤ deficiency P Q) ∧
      ∃ π : FinDist Θ, ∃ v : Y → Θ → ℝ, v ∈ Set.Icc 0 1 ∧
        decisionValue π P v - decisionValue π Q v = deficiency P Q :=
  deficiency_attained P Q

example (P : Θ → FinDist Y) (Q : Θ → FinDist Z) (d : ℝ) :
    (∃ K : Z → FinDist Y, ∀ t, rowError P Q K t ≤ d) ↔
      ∀ π : FinDist Θ, ∃ K : Z → FinDist Y, reconstructionError π P Q K ≤ d :=
  exists_decoder_iff_forall_prior_exists P Q d

example (π : FinDist Θ) (P : Θ → FinDist Y) (Q : Θ → FinDist Z)
    (u : A → Θ → ℝ) (hu : ∀ a b t, u b t - u a t ≤ 200) :
    decisionValue π P u - decisionValue π Q u ≤ deficiency P Q * 200 :=
  decisionValue_sub_le_deficiency_mul π P Q u hu

/-- Silence costs half a unit in the binary experiment. -/
example : deficiency (fun t : Bool ↦ FinDist.pure t) (fun _ ↦ FinDist.pure ()) = 1 / 2 := by
  rw [deficiency_perfect_noInfo]
  norm_num

/-- Reversing the comparison gives zero loss. -/
example : deficiency (fun _ : Bool ↦ FinDist.pure ()) FinDist.pure = 0 := by
  apply (deficiency_eq_zero_iff _ _).mpr
  exact ⟨fun _ ↦ FinDist.pure (), fun _ ↦ FinDist.finMixture_pure_left _ _⟩

/-- A decoder with perfect performance for a single prior can fail completely
in an omitted state. This does not contradict the all-prior criterion. -/
example :
    let P := fun t : Bool ↦ FinDist.pure t
    let Q := fun _ : Bool ↦ FinDist.pure ()
    let K := fun _ : Unit ↦ FinDist.pure true
    reconstructionError (FinDist.pure true) P Q K = 0 ∧ rowError P Q K false = 1 := by
  intro P Q K
  constructor
  · rw [reconstructionError_eq_zero_iff]
    intro t ht
    cases t <;> simp [P, Q, K] at *
  · norm_num [rowError, P, Q, K, FinDist.pure_pmf, Fintype.sum_bool]
