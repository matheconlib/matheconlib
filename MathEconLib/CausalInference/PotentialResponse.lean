/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import Mathlib.Init

/-!
# Potential responses

A potential response gives a value for each regime and evaluation index. The index
can represent a unit, a state, or both. Selection evaluates the response at the
regime specified for each index. Composition substitutes one response into another
at the same index. Neither operation asserts consistency with a recorded outcome.

For realized whole-population interventions, use states as indices and vectors of
unit outcomes (or trajectories) as values. Selecting one allocation profile at each
state then gives outcomes under a common allocation, allowing interference. Selecting
arbitrary profiles separately at each unit need not describe a single realized allocation.

Adapted from Bo Cowgill's `Statlib.Causal.PotentialResponse` (stat-lib/statlib#41).
-/

@[expose] public section

namespace MathEconLib.CausalInference

/-- A schedule of responses indexed by regime and evaluation index. -/
abbrev PotentialResponse (R : Type*) (I : Type*) (V : Type*) := R → I → V

namespace PotentialResponse

variable {R : Type*} {I : Type*} {V : Type*} {Z : Type*}

/-- Evaluate the response at the regime specified for each index. -/
def select (Y : PotentialResponse R I V) (a : I → R) : I → V :=
  fun i ↦ Y (a i) i

/-- At each index, supply the regime induced by the inner response to the outer response. -/
def comp (Y : PotentialResponse R I V) (D : PotentialResponse Z I R) : PotentialResponse Z I V :=
  fun z i ↦ Y (D z i) i

@[simp] theorem select_apply (Y : PotentialResponse R I V) (a : I → R) (i : I) :
    select Y a i = Y (a i) i := rfl

@[simp] theorem comp_apply (Y : PotentialResponse R I V) (D : PotentialResponse Z I R)
    (z : Z) (i : I) : comp Y D z i = Y (D z i) i := rfl

/-- Selecting a composed response is the same as first selecting the induced regime. -/
theorem select_comp (Y : PotentialResponse R I V) (D : PotentialResponse Z I R) (z : I → Z) :
    select (comp Y D) z = select Y (select D z) := rfl

end PotentialResponse

end MathEconLib.CausalInference
