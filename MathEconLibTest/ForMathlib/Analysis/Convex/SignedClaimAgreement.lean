/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib

/-!
# Signed valuation agreement through the public import
-/

namespace MathEconLibTest.SignedClaimAgreement

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι]
  (c : E →ₗ[ℝ] ℝ) (D : E →ₗ[ℝ] (ι → ℝ))

example (h : ∃ p : ι → ℝ, ∀ x, c x = p ⬝ᵥ D x) (y : ι → ℝ) :
    y ∈ D.range ↔ ∀ p q : ι → ℝ, (∀ x, c x = p ⬝ᵥ D x) →
      (∀ x, c x = q ⬝ᵥ D x) → p ⬝ᵥ y = q ⬝ᵥ y :=
  c.mem_range_iff_forall_dotProduct_eq D h y

end MathEconLibTest.SignedClaimAgreement
