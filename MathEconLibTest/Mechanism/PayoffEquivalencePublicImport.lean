/-
Copyright (c) 2026 Bradford Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bradford Cowgill
-/
module

public import MathEconLib

/-!
# Public import for common-support payoff equivalence

The shared payoff increment theorem is available through the library umbrella alone.
-/

@[expose] public section

namespace MathEconLibTest.Mechanism.PayoffEquivalencePublicImport

open MathEconLib.Mechanism

example {E : Type*} [AddCommGroup E] [Module ℝ E]
    {D : Set E} {f g : E → ℝ} {l : E → E →ₗ[ℝ] ℝ} (hD : Convex ℝ D)
    (hf : ∀ x ∈ D, ∀ y ∈ D, f x + l x (y - x) ≤ f y)
    (hg : ∀ x ∈ D, ∀ y ∈ D, g x + l x (y - x) ≤ g y)
    {x y : E} (hx : x ∈ D) (hy : y ∈ D) :
    f y - f x = g y - g x :=
  sub_eq_sub_of_common_linear_supports hD hf hg hx hy

end MathEconLibTest.Mechanism.PayoffEquivalencePublicImport
