/-
Copyright (c) 2026 Ritik Jain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ritik Jain
-/
module

public import MathEconLib.Probability.FinDist.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Degenerate and binary lotteries

A lottery over a finite set of prizes `Z` is a distribution `FinDist Z`; the probability of `z`
under `p` is `p.pmf z`. `FinDist.pure z` is the sure lottery `[z]` and `FinDist.mixture α p q`
the compound lottery `α · p ⊕ (1 − α) · q`.

## Main definitions

* `degenerate`, `binary`: the lotteries `[z]` and `α · a ⊕ (1 − α) · b`.

## Main statements

* `degenerate_subset_binary`: every degenerate lottery is binary.
* `exists_mixture_pure_eq_mixture`: when `β < α` and `α − β < 1`, two binary lotteries over the
  same prizes are mixtures, with probability `α − β`, of `[a]` and `[b]` with one common lottery.

## References

* M. J. Osborne, A. Rubinstein, *Models in Microeconomic Theory* (2023), Sections 3.1 and 3.2
-/

@[expose] public section

namespace MathEconLib.Decision

open MathEconLib.Probability

universe u

variable {Z : Type u} [Fintype Z] [DecidableEq Z] {p : FinDist Z}

/-- The degenerate lotteries `[z]`. -/
noncomputable def degenerate : Set (FinDist Z) := Set.range FinDist.pure

/-- The lotteries `α · a ⊕ (1 − α) · b` over two prizes `a`, `b` (which may coincide). -/
noncomputable def binary : Set (FinDist Z) :=
  Set.range fun x : unitInterval × Z × Z =>
    FinDist.mixture x.1 (FinDist.pure x.2.1) (FinDist.pure x.2.2)

theorem mem_degenerate : p ∈ degenerate ↔ ∃ z, FinDist.pure z = p := Iff.rfl

@[simp]
theorem pure_mem_degenerate (z : Z) : FinDist.pure z ∈ (degenerate : Set (FinDist Z)) :=
  ⟨z, rfl⟩

theorem mem_binary :
    p ∈ binary ↔ ∃ (α : unitInterval) (a b : Z),
      FinDist.mixture α (FinDist.pure a) (FinDist.pure b) = p :=
  ⟨fun ⟨x, hx⟩ => ⟨x.1, x.2.1, x.2.2, hx⟩, fun ⟨α, a, b, h⟩ => ⟨(α, a, b), h⟩⟩

@[simp]
theorem mixture_mem_binary (α : unitInterval) (a b : Z) :
    FinDist.mixture α (FinDist.pure a) (FinDist.pure b) ∈ (binary : Set (FinDist Z)) :=
  ⟨(α, a, b), rfl⟩

theorem degenerate_subset_binary : (degenerate : Set (FinDist Z)) ⊆ binary := by
  rintro _ ⟨z, rfl⟩
  exact ⟨(1, z, z), FinDist.mixture_one _ _⟩

/-- When `β < α` and `α − β < 1`, the lotteries `α · a ⊕ (1 − α) · b` and
`β · a ⊕ (1 − β) · b` mix `[a]` and `[b]`, with probability `α − β`, with one common lottery. -/
theorem exists_mixture_pure_eq_mixture (a b : Z) {α β : unitInterval} (hβα : (β : ℝ) < α)
    (hα : (α : ℝ) - β < 1) :
    ∃ (t β' : unitInterval), (t : ℝ) = α - β ∧
      FinDist.mixture α (FinDist.pure a) (FinDist.pure b) = FinDist.mixture t (FinDist.pure a)
        (FinDist.mixture β' (FinDist.pure a) (FinDist.pure b)) ∧
      FinDist.mixture β (FinDist.pure a) (FinDist.pure b) = FinDist.mixture t (FinDist.pure b)
        (FinDist.mixture β' (FinDist.pure a) (FinDist.pure b)) := by
  have h1 : (0 : ℝ) < 1 - (α - β) := by linarith
  refine ⟨⟨α - β, Set.mem_Icc.2 ⟨by linarith, by linarith [α.2.2, β.2.1]⟩⟩,
    ⟨β / (1 - (α - β)), Set.mem_Icc.2 ⟨div_nonneg β.2.1 h1.le,
      (div_le_one h1).2 (by linarith [α.2.2])⟩⟩, rfl, ?_, ?_⟩ <;>
  · refine FinDist.ext _ _ fun z => ?_
    simp only [FinDist.mixture_pmf]
    field_simp
    ring

end MathEconLib.Decision
