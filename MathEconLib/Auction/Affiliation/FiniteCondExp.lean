/-
Copyright (c) 2026 Bo Cowgill, Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill, Sven Hardy Benson
-/
module

public import MathEconLib.Auction.Affiliation.Basic
public import Mathlib
public import MathEconLib.ForMathlib.Order.StrongSetOrder
import MathEconLib.ForMathlib.Order.WeightedEventComparison

/-! # Finite conditional expectations

This file provides elementary infrastructure for conditional expectations
with respect to finite, possibly unnormalized weights.

For a weight function `f : α → ℝ`, a function `g : α → ℝ`, and a finite set
`A : Finset α`, `condExpOn f g A` is the `f`-weighted average of `g` on `A`:

`(∑ x ∈ A, g x * f x) / (∑ x ∈ A, f x)`.

The formula accepts arbitrary real weights. Its probability interpretation requires
nonnegative weights and positive total weight on the conditioning set. No global
unit-mass assumption is needed: positive rescaling cancels between numerator and
denominator. Zero total weight instead gives Lean's totalized value `0`, not a
conditional probability model. The normalized comparison theorems exclude this case through
positive event masses.

The definition itself is independent of affiliation.  The comparison
theorems in this file use affiliation to compare two finite conditioning
events related by the lattice order.  `MonotoneCondExp.lean` applies the
general result to signal slices to prove monotonicity of conditional averages, and
`WinnersCurse.lean` applies it to winning and own-signal slices to prove the finite
winner's-curse inequality.
-/

namespace MathEconLib

@[expose] public section

open Finset

namespace Auction.Affiliation

/-- The weighted average of `g` on the finite set `A`, computed using
the possibly unnormalized weights `f`.

The denominator normalizes the restriction of `f` to `A`.  If the total
weight of `A` is zero, division has Lean's usual value `0`; comparison
theorems assume positive total event masses whenever a genuine
conditional average is required. For nonnegative weights and positive total mass,
this is conditional expectation under the discrete law obtained by normalization;
it does not condition a separately supplied continuous signal law. -/
noncomputable def condExpOn {α : Type*} (f g : α → ℝ) (A : Finset α) : ℝ :=
  (∑ x ∈ A, g x * f x) / (∑ x ∈ A, f x)

/-- A nonempty finite set has positive total weight when every one of its
elements has positive weight.  The positivity assumption is stated on a
larger set `S`, matching later applications where `A` is a conditioning event
inside a finite support. -/
theorem sum_pos_on_of_pos {α : Type*} {f : α → ℝ} {S A : Finset α}
    (hpos : ∀ x ∈ S, 0 < f x) (hAS : A ⊆ S) (hA : A.Nonempty) :
    0 < ∑ x ∈ A, f x :=
  Finset.sum_pos (fun x hx => hpos x (hAS hx)) hA

/-- Adding a constant to `g` adds the same constant to its conditional
expectation on a finite set of nonzero total weight.

This elementary identity is what allows later comparison theorems to shift a
monotone function until it is nonnegative, apply a nonnegative result, and
then cancel the common shift. -/
theorem condExpOn_add_const {α : Type*} (f g : α → ℝ) (A : Finset α) (c : ℝ)
    (hmass : (∑ x ∈ A, f x) ≠ 0) :
    condExpOn f (fun x => g x + c) A = condExpOn f g A + c := by
  simp only [condExpOn]
  -- Separate the original weighted numerator from the contribution of `c`.
  rw [show (∑ x ∈ A, (g x + c) * f x) =
        (∑ x ∈ A, g x * f x) + c * ∑ x ∈ A, f x by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => by ring]
  -- Divide the two terms separately; the mass in the second term cancels.
  rw [add_div, mul_div_assoc, div_self hmass, mul_one]

/-! ## Finite lattice event comparison -/

/-- Strongly ordered finite events with nonnegative weights and positive masses
have ordered conditional averages of every payoff monotone on their union,
whenever the mixed-pair product inequality holds. The weights may vanish at individual points. -/
theorem condExpOn_le_condExpOn_of_strongSetLE {α : Type*} [DistribLattice α]
    {f g : α → ℝ} {A B : Finset α}
    (horder : StrongSetLE (A : Set α) (B : Set α))
    (hf : ∀ x, x ∈ A ∨ x ∈ B → 0 ≤ f x)
    (hg : MonotoneOn g ((A : Set α) ∪ (B : Set α)))
    (hmul : ∀ a ∈ A, ∀ b ∈ B, f a * f b ≤ f (a ⊓ b) * f (a ⊔ b))
    (hA : 0 < ∑ x ∈ A, f x) (hB : 0 < ∑ x ∈ B, f x) :
    condExpOn f g A ≤ condExpOn f g B := by
  unfold condExpOn
  rw [div_le_div_iff₀ hA hB]
  exact sum_mul_sum_le_of_strongSetLE horder hf hg hmul

/-! ## The affiliation comparison before normalization -/

/-- The cross-multiplied comparison for finite conditional expectations.

Let `f` be affiliated weights that are positive on a finite sublattice `S`,
and let `g` be a nondecreasing function that is nonnegative on `S`.  Suppose
that `A` and `B` are subsets of `S` such that, for every `a ∈ A` and `b ∈ B`,

* the pointwise supremum `a ⊔ b` belongs to `B`, and
* the pointwise infimum `a ⊓ b` belongs to `A`.

Then

`(∑ x ∈ A, g x * f x) * (∑ x ∈ B, f x) ≤`
`  (∑ x ∈ B, g x * f x) * (∑ x ∈ A, f x)`.

This is the numerator-and-denominator comparison that will yield
`condExpOn f g A ≤ condExpOn f g B` once both total weights are known to be
positive.  It is a compatibility specialization of the shared finite lattice comparison,
which no longer needs global strict positivity, a common sublattice, or a
nonnegative payoff.

This theorem is the common Ahlswede–Daykin step used by the finite monotonicity
and winner's-curse theorems. -/
theorem sum_mul_sum_le_of_affiliated {n : ℕ}
    {f g : (Fin n → ℝ) → ℝ} {S A B : Finset (Fin n → ℝ)}
    (hf : Affiliated f) (hpos : ∀ x ∈ S, 0 < f x)
    (hsub : IsSublattice (↑S : Set (Fin n → ℝ)))
    (hg : Monotone g) (hg0 : ∀ x ∈ S, 0 ≤ g x)
    (hAS : A ⊆ S) (hBS : B ⊆ S)
    (hsupAB : ∀ a ∈ A, ∀ b ∈ B, a ⊔ b ∈ B)
    (hinfAB : ∀ a ∈ A, ∀ b ∈ B, a ⊓ b ∈ A) :
    (∑ x ∈ A, g x * f x) * (∑ x ∈ B, f x) ≤
      (∑ x ∈ B, g x * f x) * (∑ x ∈ A, f x) := by
  -- The compatibility statement retains its original (now redundant) premises.
  have _ := hsub
  have _ := hg0
  apply sum_mul_sum_le_of_strongSetLE
  · exact fun a ha b hb ↦ ⟨hinfAB a ha b hb, hsupAB a ha b hb⟩
  · intro x hx
    exact (hpos x (hx.elim (fun ha => hAS ha) (fun hb => hBS hb))).le
  · exact hg.monotoneOn _
  · intro a _ b _
    simpa only [mul_comm (f (a ⊔ b))] using hf a b

/-! ## Normalized comparison for nonnegative functions -/

/-- The normalized finite conditional-expectation comparison for a
nonnegative monotone function.

Under the assumptions of `sum_mul_sum_le_of_affiliated`, suppose in addition
that `A` and `B` are nonempty.  Positivity of `f` on `S`, together with
`A ⊆ S` and `B ⊆ S`, then makes the total weight of each set strictly
positive.  We may therefore divide the cross-multiplied comparison by those
two weights and obtain

`condExpOn f g A ≤ condExpOn f g B`.

The supremum and infimum assumptions say that `A` is lattice-lower than `B`:
combining a point of `A` with a point of `B` sends their infimum back to `A`
and their supremum back to `B`.  Affiliation then ensures that every
nondecreasing, nonnegative `g` has a weakly lower conditional expectation on
`A` than on `B`. -/
theorem condExpOn_le_condExpOn_of_affiliated_of_nonneg {n : ℕ}
    {f g : (Fin n → ℝ) → ℝ} {S A B : Finset (Fin n → ℝ)}
    (hf : Affiliated f) (hpos : ∀ x ∈ S, 0 < f x)
    (hsub : IsSublattice (↑S : Set (Fin n → ℝ)))
    (hg : Monotone g) (hg0 : ∀ x ∈ S, 0 ≤ g x)
    (hAS : A ⊆ S) (hBS : B ⊆ S)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hsupAB : ∀ a ∈ A, ∀ b ∈ B, a ⊔ b ∈ B)
    (hinfAB : ∀ a ∈ A, ∀ b ∈ B, a ⊓ b ∈ A) :
    condExpOn f g A ≤ condExpOn f g B := by
  have hA_mass : 0 < ∑ x ∈ A, f x :=
    sum_pos_on_of_pos hpos hAS hA
  have hB_mass : 0 < ∑ x ∈ B, f x :=
    sum_pos_on_of_pos hpos hBS hB
  unfold condExpOn
  rw [div_le_div_iff₀ hA_mass hB_mass]
  exact sum_mul_sum_le_of_affiliated
    hf hpos hsub hg hg0 hAS hBS hsupAB hinfAB

/-! ## Removing the nonnegativity assumption -/

/-- The normalized finite conditional-expectation comparison for an arbitrary
monotone function.

This preserves the original statement as a specialization of the signed finite
lattice comparison. The supplied positive weights and nonempty events ensure
that the two normalizing masses are positive.
-/
theorem condExpOn_le_condExpOn_of_affiliated {n : ℕ}
    {f g : (Fin n → ℝ) → ℝ} {S A B : Finset (Fin n → ℝ)}
    (hf : Affiliated f) (hpos : ∀ x ∈ S, 0 < f x)
    (hsub : IsSublattice (↑S : Set (Fin n → ℝ)))
    (hg : Monotone g)
    (hAS : A ⊆ S) (hBS : B ⊆ S)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hsupAB : ∀ a ∈ A, ∀ b ∈ B, a ⊔ b ∈ B)
    (hinfAB : ∀ a ∈ A, ∀ b ∈ B, a ⊓ b ∈ A) :
    condExpOn f g A ≤ condExpOn f g B := by
  -- The compatibility statement retains the common-sublattice premise.
  have _ := hsub
  apply condExpOn_le_condExpOn_of_strongSetLE
  · exact fun a ha b hb ↦ ⟨hinfAB a ha b hb, hsupAB a ha b hb⟩
  · intro x hx
    exact (hpos x (hx.elim (fun ha => hAS ha) (fun hb => hBS hb))).le
  · exact hg.monotoneOn _
  · intro a _ b _
    simpa only [mul_comm (f (a ⊔ b))] using hf a b
  · exact sum_pos_on_of_pos hpos hAS hA
  · exact sum_pos_on_of_pos hpos hBS hB

end Auction.Affiliation

end

end MathEconLib
