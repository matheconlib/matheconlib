/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.QuantalPricing.Game
import MathEconLib.ForMathlib.Schauder

/-!
# Existence for finite pricing games

A continuous logit reply maps the product of the firms' probability simplices into
itself. Schauder gives existence without a restriction on the size of interactions.
The economic application takes a strictly positive noise level for each firm.

Richard D. McKelvey and Thomas R. Palfrey (1995), *Quantal Response Equilibria
for Normal Form Games*, Games and Economic Behavior 10(1), 6–38.
[Article](https://doi.org/10.1006/game.1995.1023). This proof covers finite logit responses.
-/

@[expose] public section

namespace MathEconLib.Examples.Econometrics.QuantalPricing

variable {I : Type*} [Fintype I] [DecidableEq I] {A : I → Type*}
  [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

/-- Each finite logit pricing game has an equilibrium. The formula for the reply
is continuous even when the scale parameter has no economic interpretation. -/
theorem exists_reply (U : Payoff A) (τ : I → ℝ) : ∃ p, reply U τ p = p := by
  let K := {p : Profile A | ∀ i, Simplex (p i)}
  have hk : IsCompact K :=
    isCompact_pi_infinite (s := fun i ↦ {v : A i → ℝ | Simplex v})
      (fun i ↦ compact_simplex (A i))
  have hv : Convex ℝ K := by
    intro p hp q hq a b ha hb hab i
    constructor
    · intro j
      exact add_nonneg (mul_nonneg ha ((hp i).1 j)) (mul_nonneg hb ((hq i).1 j))
    · change ∑ j, (a * p i j + b * q i j) = 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        (hp i).2, (hq i).2, mul_one, mul_one, hab]
  have hm : Set.MapsTo (reply U τ) K K := fun p _ ↦ reply_simplex U τ p
  obtain ⟨p, _, h⟩ := (continuous_reply U τ).continuousOn.exists_fixedPt_of_isConvex_isCompact
    hk hv ⟨_, reply_simplex U τ 0⟩ hm
  exact ⟨p, h⟩

end MathEconLib.Examples.Econometrics.QuantalPricing
