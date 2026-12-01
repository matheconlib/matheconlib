/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import MathEconLib.Competition.Cap

import Mathlib.Tactic.Linarith

/-!
# Tradable permits under a cap

A cap `L (aggregate a) ≤ b` on a supporting-price problem (`MathEconLib.Competition.Cap`) is
implemented by tradable permits: each firm must hold `L (contribution i x)` permits, bought at the
price `λ`. A *permit equilibrium* is a profile of responses to the permit price, at a nonnegative
price that clears the market: the cap is met, and complementary slackness holds (either all
permits are used or the price is zero). Under certainty this is Montgomery's competitive permit
market.

* `IsPermitEquilibrium.isPriceResponse` and `isPermitEquilibrium_of_isPriceResponse`: a permit
  equilibrium at price `λ` is a tax response at the tax `λ`, and a tax response at a nonnegative
  tax is a permit equilibrium for the cap set at its own total. The two instruments reach the same
  allocations, at a permit price equal to the tax.
* `IsPermitEquilibrium.mem_capWelfareMaximizers_of_damage_const`: when the damage does not depend
  on the aggregate, a permit equilibrium maximizes total benefit among the profiles meeting the
  cap, so it reaches the cap at least total abatement cost.

As in the supporting-price module, the model is deterministic and price-taking, and permit
payments are transfers. Not covered here: the existence of a clearing price, banking, initial
allocations, and uncertainty.

## References

W. D. Montgomery, « Markets in licenses and efficient pollution control programs », Journal of
Economic Theory 5(3) (1972), 395–418.
-/

@[expose] public noncomputable section

namespace MathEconLib.Competition.SupportingPrice

variable {I : Type*} {A : I → Type*} {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace Problem

variable (P : Problem I A E) [Fintype I]

/-- A permit equilibrium under the cap `L (aggregate a) ≤ b`: every firm responds to the permit
price `lam`, which is nonnegative, and the market clears with complementary slackness. -/
structure IsPermitEquilibrium (L : E →ₗ[ℝ] ℝ) (b lam : ℝ) (a : (i : I) → A i) : Prop where
  isPriceResponse : P.IsPriceResponse (lam • L) a
  price_nonneg : 0 ≤ lam
  le_cap : L (P.aggregate a) ≤ b
  complementary_slackness : lam * (L (P.aggregate a) - b) = 0

variable {P}

/-- A tax response at a nonnegative tax is a permit equilibrium for the cap set at its own total,
at a permit price equal to the tax. -/
theorem isPermitEquilibrium_of_isPriceResponse {L : E →ₗ[ℝ] ℝ} {tau : ℝ} {a : (i : I) → A i}
    (h : P.IsPriceResponse (tau • L) a) (htau : 0 ≤ tau) :
    P.IsPermitEquilibrium L (L (P.aggregate a)) tau a :=
  ⟨h, htau, le_rfl, by simp⟩

/-- **Montgomery, least cost.** When the damage does not depend on the aggregate, a permit
equilibrium maximizes welfare, hence total benefit, among the profiles meeting the cap. -/
theorem IsPermitEquilibrium.mem_capWelfareMaximizers_of_damage_const {L : E →ₗ[ℝ] ℝ}
    {b lam : ℝ} {a : (i : I) → A i} (h : P.IsPermitEquilibrium L b lam a)
    (hD : ∀ z z', P.damage z = P.damage z') :
    a ∈ P.capWelfareMaximizers L b :=
  mem_capWelfareMaximizers_of_isPriceResponse (p := 0) (S := Set.univ)
    (by simpa using h.isPriceResponse) h.le_cap h.price_nonneg h.complementary_slackness
    (fun _ _ ↦ trivial) fun z' _ ↦ by simp [hD z' (P.aggregate a)]

end Problem

end MathEconLib.Competition.SupportingPrice
