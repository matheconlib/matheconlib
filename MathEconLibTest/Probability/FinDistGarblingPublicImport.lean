/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib
import MathEconLibExamples.Probability.GarblingNoisySharp

/-!
# Public garbling rank certificate and sharp finite example
-/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.Probability.FinDist

variable {Θ Y Z : Type*} [Finite Θ] [Nonempty Θ] [Fintype Y] [Fintype Z] [Nonempty Z]

example (P : Θ → FinDist Y) (Q : Θ → FinDist Z) (δ : ℝ) :
    (∃ M : Y → FinDist Z, ∀ θ, ((P θ).finMixture M).tv (Q θ) ≤ δ) ↔
    (∀ S : Finset Θ, S.card ≤
      Module.finrank ℝ (Submodule.span ℝ (Set.range (fun θ y ↦ (P θ).pmf y))) *
        (Fintype.card Z - 1) + 1 →
      ∃ M : Y → FinDist Z, ∀ θ ∈ S, ((P θ).finMixture M).tv (Q θ) ≤ δ) :=
  common_noisy_garbling_rank_local_iff P Q δ

example :
    ∀ S : Finset (Option (Fin 2 × Fin 2)), S.card ≤ 4 →
      ∃ M : Fin 2 → FinDist (Option (Fin 2)), ∀ s ∈ S,
        (finMixture (specialistSource 2 2 s) M).tv (specialistTarget 2 2 s) ≤ 3/5 :=
  noisy_rank_two_three_outputs.1

example (M : Fin 2 → FinDist (Option (Fin 2))) (δ : ℝ)
    (h : ∀ s, (finMixture (specialistSource 2 2 s) M).tv (specialistTarget 2 2 s) ≤ δ) :
    2/3 ≤ δ :=
  noisy_rank_two_three_outputs.2.1 M δ h
