/-
Copyright (c) 2026 Ritik Jain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ritik Jain
-/
module

import MathEconLib.Decision.Lottery
import Mathlib.Tactic.NormNum

/-!
# Degenerate and binary lotteries: worked examples
-/

-- This module only contains anonymous examples.
set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.Decision

example : (FinDist.mixture ⟨0.6, by norm_num, by norm_num⟩ (FinDist.pure (0 : Fin 3))
      (FinDist.pure 2)).pmf 0 = 0.6 ∧
    (FinDist.mixture ⟨0.6, by norm_num, by norm_num⟩ (FinDist.pure (0 : Fin 3))
      (FinDist.pure 2)).pmf 1 = 0 := by
  simp only [FinDist.mixture_pmf, FinDist.pure_pmf]
  norm_num

example (b : Fin 3) :
    FinDist.mixture ⟨0.6, by norm_num, by norm_num⟩ (FinDist.pure b) (FinDist.pure b) =
      FinDist.pure b :=
  FinDist.mixture_self _ _

example (α : unitInterval) (q : FinDist (Fin 3)) (hq : q.pmf 0 = 0.2) :
    (FinDist.mixture α (FinDist.mixture ⟨0.6, by norm_num, by norm_num⟩ (FinDist.pure 0)
      (FinDist.pure 2)) q).pmf 0 = α * 0.6 + (1 - α) * 0.2 := by
  simp only [FinDist.mixture_pmf, FinDist.pure_pmf, hq]
  norm_num

example (p q : FinDist (Fin 2)) : FinDist.mixture 0 p q = q := FinDist.mixture_zero p q

/-- A binary lottery has at most two prizes in its support. -/
example (p : FinDist (Fin 3)) (hp : p ∈ binary) : p.support.card ≤ 2 := by
  obtain ⟨α, a, b, rfl⟩ := mem_binary.1 hp
  calc (FinDist.mixture α (FinDist.pure a) (FinDist.pure b)).support.card
        ≤ ({a, b} : Finset (Fin 3)).card := by
        refine Finset.card_le_card fun z hz => ?_
        simp only [FinDist.support, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra h
        rw [not_or] at h
        simp only [FinDist.mixture_pmf, FinDist.pure_pmf, Ne.symm h.1, Ne.symm h.2, ite_false,
          mul_zero, add_zero, lt_self_iff_false] at hz
    _ ≤ 2 := Finset.card_le_two
