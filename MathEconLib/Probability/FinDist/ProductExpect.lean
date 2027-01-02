/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import MathEconLib.Probability.FinDist.Simplex
public import MathEconLib.Probability.FinDist.Expect

/-!
# Product expectations under independent finite laws

Independent choices can have different action sets and distributions. If a payoff
is the product of one factor for each choice, its expectation is the product of the
individual expected factors. Applications include mixed strategies and location draws.
-/

@[expose] public section

namespace MathEconLib.Probability.FinDist

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- Under a product law each coordinate may have its own type, law and payoff. -/
theorem expect_productD_prod {β : C → Type*} [∀ c, Fintype (β c)]
    (p : ∀ c, FinDist (β c)) (g : ∀ c, β c → ℝ) :
    (productD p).expect (fun v ↦ ∏ c, g c (v c)) = ∏ c, (p c).expect (g c) := by
  simp only [expect, smul_eq_mul, pmf_eq_coe]
  rw [Fintype.prod_sum (κ := β) (fun c r ↦ p c r * g c r)]
  simp only [Finset.prod_mul_distrib]
  rfl

end MathEconLib.Probability.FinDist
