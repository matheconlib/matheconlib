/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

import MathEconLib.Mechanism

/-!
# Public Roberts interface

The mechanism umbrella exposes positive association of differences, its derivation from slice
weak monotonicity, and Roberts' theorem with its cyclic-monotonicity and DSIC corollaries. The
theorems need finitely many outcomes, at least three of them, and an onto rule, and nothing about
the number of agents.
-/

open MathEconLib MathEconLib.Mechanism MathEconLib.Mechanism.DirectMechanism
open MathEconLib.Mechanism.DirectMechanism.Quasilinear

variable {I A : Type*}

example (f : (I → A → ℝ) → A) : PositiveAssociation f ↔ ∀ v w : I → A → ℝ,
    (∀ i d, d ≠ f v → v i (f v) - v i d < w i (f v) - w i d) → f w = f v := Iff.rfl

example [Finite I] [DecidableEq I] (f : (I → A → ℝ) → A)
    (hmon : SliceWeaklyMonotone (fun _ (t : A → ℝ) a ↦ t a) f) : PositiveAssociation f :=
  positiveAssociation_of_sliceWeaklyMonotone hmon

variable [Fintype I] [DecidableEq I] [Finite A]

example (hA : 2 < Nat.card A) (f : (I → A → ℝ) → A) (hf : Function.Surjective f)
    (hmon : SliceWeaklyMonotone (fun _ (t : A → ℝ) a ↦ t a) f) : IsAffineMaximizer f :=
  isAffineMaximizer_of_sliceWeaklyMonotone hA hf hmon

example (hA : 2 < Nat.card A) (f : (I → A → ℝ) → A) (hf : Function.Surjective f)
    (hcm : SliceCyclicallyMonotone (fun _ (t : A → ℝ) a ↦ t a) f) : IsAffineMaximizer f :=
  isAffineMaximizer_of_sliceCyclicallyMonotone hA hf hcm

example (hA : 2 < Nat.card A) (M : DirectMechanism I (fun _ ↦ A → ℝ) A)
    (hf : Function.Surjective M.outcome) (hM : IsDSIC (.ofPrivate fun _ t a ↦ t a) M) :
    IsAffineMaximizer M.outcome :=
  isAffineMaximizer_of_isDSIC hA hf hM
