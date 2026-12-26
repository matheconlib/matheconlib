/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib
import Mathlib.Tactic.NormNum

/-! Check the common-decoder quantifier order through the public import. -/

set_option linter.privateModule false

open MathEconLib.Decision MathEconLib.Probability

variable {Θ Y Z : Type*} [Fintype Θ] [Fintype Y] [Fintype Z] [Nonempty Y]

example (π : FinDist Θ) (P : Θ → FinDist Y) (Q : Θ → FinDist Z) (d : ℝ) :
    (∃ K : Z → FinDist Y, reconstructionError π P Q K ≤ d) ↔
      ∀ v : Y → Θ → ℝ, v ∈ Set.Icc 0 1 → decisionValue π P v - decisionValue π Q v ≤ d :=
  exists_reconstruction_iff π P Q d

example (π : FinDist Θ) (P : Θ → FinDist Y) (Q : Θ → FinDist Z) :
    ∃ K : Z → FinDist Y, ∃ v : Y → Θ → ℝ, v ∈ Set.Icc 0 1 ∧
      reconstructionError π P Q K = decisionValue π P v - decisionValue π Q v :=
  exists_reconstructionError_eq_decisionValue_sub π P Q

/-- A fresh fair draw after silence has error one half for a fair binary state. -/
example : reconstructionError (FinDist.uniform : FinDist Bool) FinDist.pure
    (fun _ ↦ FinDist.pure ()) (fun _ ↦ FinDist.uniform) = 1 / 2 := by
  norm_num [reconstructionError, FinDist.finMixture_pmf, FinDist.uniform_pmf,
    FinDist.pure_pmf, Fintype.sum_bool]

/-- A decoder that always answers true fails on the false state, yet incurs
zero error when all prior mass is on true. -/
example :
    let P := fun t : Bool ↦ FinDist.pure t
    let Q := fun _ : Bool ↦ FinDist.pure ()
    let K := fun _ : Unit ↦ FinDist.pure true
    reconstructionError (FinDist.pure true) P Q K = 0 ∧
      FinDist.finMixture (Q false) K ≠ P false := by
  intro P Q K
  constructor
  · rw [reconstructionError_eq_zero_iff]
    intro t ht
    cases t <;> simp [P, Q, K] at *
  · intro h
    have he := congrArg (fun p : FinDist Bool ↦ p.pmf true) h
    simp [P, Q, K] at he
