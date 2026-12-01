/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import MathEconLib.Competition.Cap

/-!
# Tradable permits under a cap

A reduced-form, one-cap version of Montgomery's permit market. A cap `L (aggregate a) ≤ b` on a
supporting-price problem (`MathEconLib.Competition.Cap`) is implemented by tradable permits: firm
`i` taking the action `x` needs `L (contribution i x)` permits, bought at the price `λ`. The API
allows this quantity to be signed, so it is a net demand for permits; an application in which it
means gross permit use supplies nonnegative use on each firm's feasible menu. A *permit
equilibrium* is a profile of responses to the permit price, at a nonnegative price, such that the
cap is met and complementary slackness holds: either all permits are used or the price is zero,
in which case permits may go unused.

* `IsPermitEquilibrium.isPriceResponse`: a permit-equilibrium profile is a response to the tax
  `λ` per unit of `L`. Conversely, `IsPriceResponse.isPermitEquilibrium_at_aggregate`: a response
  to a nonnegative tax is a permit equilibrium for the cap set at its own realized total. For a
  prescribed cap `b`, a tax response is a permit equilibrium only when it also meets the cap and
  complementary slackness (`isPermitEquilibrium_iff`).
* `IsPermitEquilibrium.isMaxOn_totalBenefit`: a permit equilibrium maximizes total benefit among
  the profiles meeting the cap, whatever the damage; with a fixed benefit benchmark this is the
  least total abatement cost of meeting the cap.
* `IsPermitEquilibrium.mem_capWelfareMaximizers_of_damage_const`: the welfare form of the same
  statement when the damage does not depend on the aggregate.

As in the supporting-price module, the model is deterministic and price-taking, and permit
payments are transfers. Not covered here: several caps, the existence of a clearing price,
banking, initial allocations, and uncertainty.

## References

W. D. Montgomery, « Markets in licenses and efficient pollution control programs », Journal of
Economic Theory 5(3) (1972), 395–418, §3.1, Theorem 3.2. DOI 10.1016/0022-0531(72)90049-X.
-/

@[expose] public noncomputable section

namespace MathEconLib.Competition.SupportingPrice

variable {I : Type*} {A : I → Type*} {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace Problem

variable (P : Problem I A E) [Fintype I]

/-- Total private benefit of a profile, before damage. -/
def totalBenefit (a : (i : I) → A i) : ℝ := ∑ i, P.benefit i (a i)

/-- A permit equilibrium under the cap `L (aggregate a) ≤ b`: every firm responds to the permit
price `lam`, which is nonnegative, and the market clears with complementary slackness. -/
structure IsPermitEquilibrium (L : E →ₗ[ℝ] ℝ) (b lam : ℝ) (a : (i : I) → A i) : Prop where
  isPriceResponse : P.IsPriceResponse (lam • L) a
  price_nonneg : 0 ≤ lam
  le_cap : L (P.aggregate a) ≤ b
  complementary_slackness : lam * (L (P.aggregate a) - b) = 0

variable {P}

theorem isPermitEquilibrium_iff {L : E →ₗ[ℝ] ℝ} {b lam : ℝ} {a : (i : I) → A i} :
    P.IsPermitEquilibrium L b lam a ↔ P.IsPriceResponse (lam • L) a ∧ 0 ≤ lam ∧
      L (P.aggregate a) ≤ b ∧ (lam = 0 ∨ L (P.aggregate a) = b) := by
  rw [← sub_eq_zero (a := L (P.aggregate a)), ← mul_eq_zero]
  exact ⟨fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩, fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- A response to a nonnegative tax is a permit equilibrium for the cap set at its own realized
total, at a permit price equal to the tax. -/
theorem IsPriceResponse.isPermitEquilibrium_at_aggregate {L : E →ₗ[ℝ] ℝ} {tau : ℝ}
    {a : (i : I) → A i} (h : P.IsPriceResponse (tau • L) a) (htau : 0 ≤ tau) :
    P.IsPermitEquilibrium L (L (P.aggregate a)) tau a :=
  ⟨h, htau, le_rfl, by simp⟩

theorem IsPermitEquilibrium.mem_capFeasibleProfiles {L : E →ₗ[ℝ] ℝ} {b lam : ℝ}
    {a : (i : I) → A i} (h : P.IsPermitEquilibrium L b lam a) :
    a ∈ P.capFeasibleProfiles L b :=
  ⟨h.isPriceResponse.mem_feasible, h.le_cap⟩

/-- **Montgomery, least cost.** A permit equilibrium maximizes total benefit among the profiles
meeting the cap. -/
theorem IsPermitEquilibrium.isMaxOn_totalBenefit {L : E →ₗ[ℝ] ℝ} {b lam : ℝ}
    {a : (i : I) → A i} (h : P.IsPermitEquilibrium L b lam a) :
    IsMaxOn P.totalBenefit (P.capFeasibleProfiles L b) a := by
  -- the cap theorem for the same firms with no damage, whose welfare is total benefit
  have hmax := mem_capWelfareMaximizers_of_isPriceResponse
    (P := { P with damage := fun _ ↦ 0 }) (p := 0) (S := Set.univ)
    (isPriceResponse_iff.2 fun i ↦ by simpa using isPriceResponse_iff.1 h.isPriceResponse i)
    h.le_cap h.price_nonneg h.complementary_slackness (fun _ _ ↦ trivial) fun _ _ ↦ by simp
  intro a' ha'
  simpa [welfare, totalBenefit] using (mem_capWelfareMaximizers_iff.1 hmax).2 ha'

/-- When the damage does not depend on the aggregate, a permit equilibrium maximizes welfare
among the profiles meeting the cap. -/
theorem IsPermitEquilibrium.mem_capWelfareMaximizers_of_damage_const {L : E →ₗ[ℝ] ℝ}
    {b lam : ℝ} {a : (i : I) → A i} (h : P.IsPermitEquilibrium L b lam a)
    (hD : ∀ z z', P.damage z = P.damage z') :
    a ∈ P.capWelfareMaximizers L b :=
  mem_capWelfareMaximizers_of_isPriceResponse (p := 0) (S := Set.univ)
    (by simpa using h.isPriceResponse) h.le_cap h.price_nonneg h.complementary_slackness
    (fun _ _ ↦ trivial) fun z' _ ↦ by simp [hD z' (P.aggregate a)]

end Problem

end MathEconLib.Competition.SupportingPrice
