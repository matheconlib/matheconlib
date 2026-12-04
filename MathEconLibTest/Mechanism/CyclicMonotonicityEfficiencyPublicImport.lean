/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

import MathEconLib.Mechanism

/-!
# Public efficiency bridge interface

The mechanism umbrella exposes the bridge from feasible total-value maximization to slice
cyclic monotonicity and Rochet implementation. Neither the type spaces nor the outcome space are
assumed finite; only the agent set is, as total value requires.
-/

open MathEconLib MathEconLib.Mechanism MathEconLib.Mechanism.DirectMechanism
open MathEconLib.Mechanism.DirectMechanism.Quasilinear

variable {I : Type*} {T : I → Type*} {O : Type*} [Fintype I] [DecidableEq I]

example {v : (i : I) → T i → O → ℝ} {M : DirectMechanism I T O} {F : Set O}
    (hmax : IsTotalValueMaximizingOn (.ofPrivate v) M F) (i : I) (r : Profile T) :
    CyclicallyMonotone (v i) fun t ↦ M.outcome (Function.update r i t) :=
  cyclicallyMonotone_slice_of_isTotalValueMaximizingOn hmax i r

example {v : (i : I) → T i → O → ℝ} {M : DirectMechanism I T O} {F : Set O}
    (hmax : IsTotalValueMaximizingOn (.ofPrivate v) M F) :
    SliceCyclicallyMonotone v M.outcome :=
  sliceCyclicallyMonotone_of_isTotalValueMaximizingOn hmax

example {v : (i : I) → T i → O → ℝ} {M : DirectMechanism I T O} {F : Set O}
    (hmax : IsTotalValueMaximizingOn (.ofPrivate v) M F) (a : Profile T) :
    IsDSIC (.ofPrivate v) (rochet v M.outcome a) :=
  isDSIC_rochet_of_isTotalValueMaximizingOn hmax a
