/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import MathEconLib.Externalities.JointCaps

/-!
# A linear cap on the aggregate

A supporting-price problem (`MathEconLib.Externalities.SupportingPrice`) with one shared constraint:
a linear functional `L : E →ₗ[ℝ] ℝ` of the aggregate is capped, `L (aggregate a) ≤ b` (a cap on
total emissions, or on a weighted total). Welfare is now maximized over the profiles that are
privately feasible and meet the cap (`capFeasibleProfiles`), and the candidate's feasibility, cap
included, stays explicit.

The firms face the price `p + λ • L`: the damage charge `p` and a cap price `λ ≥ 0` on the capped
quantity (a permit price). If the cap price satisfies complementary slackness at the candidate,
`λ * (L z⋆ - b) = 0` with `z⋆` its aggregate, and `p` supports the damage at `z⋆` on a set
containing the aggregates of the cap-feasible profiles, then the responses maximize welfare among
the cap-feasible profiles (`mem_capWelfareMaximizers_of_isPriceResponse`). The theorem is the case
`K = Unit` of the finite-family theorem of `MathEconLib.Externalities.JointCaps`, whose proof sums
the caps weighted by their prices and applies the pointwise comparison of the supporting-price
theorem. The support set is explicit, so the statement covers both support on all privately
attainable aggregates and support on the cap-feasible ones only.

As in the supporting-price module, the model is deterministic and price-taking, and benefits and
damage are in common money units. Cap charges are signed transfers: the charge
`λ * L (aggregate a)` can be negative even at a positive price `λ`, since the cap functional `L`
can take negative values. Welfare is total benefit minus damage. The model leaves the recipient
and use of transfers open.
The cap price is nonnegative; a negative `λ` would subsidize the capped quantity and is excluded by
the hypothesis `0 ≤ λ`, which the comparison with slack profiles needs.

Not covered here: several caps, networks of capacities, the existence of the cap price, and the
converse.
-/

@[expose] public noncomputable section

namespace MathEconLib.Externalities.SupportingPrice

open MathEconLib.Choice

variable {I : Type*} {A : I → Type*} {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace Problem

variable (P : Problem I A E) [Fintype I]

/-- Profiles that are privately feasible and meet the cap `L (aggregate a) ≤ b`. -/
def capFeasibleProfiles (L : E →ₗ[ℝ] ℝ) (b : ℝ) : Set ((i : I) → A i) :=
  P.feasibleProfiles ∩ {a | L (P.aggregate a) ≤ b}

/-- Welfare-maximizing profiles under the cap: cap-feasible profiles with the greatest welfare. -/
def capWelfareMaximizers (L : E →ₗ[ℝ] ℝ) (b : ℝ) : Set ((i : I) → A i) :=
  ChoiceFunction.ofValue P.welfare (P.capFeasibleProfiles L b)

variable {P}

theorem mem_capFeasibleProfiles_iff {L : E →ₗ[ℝ] ℝ} {b : ℝ} {a : (i : I) → A i} :
    a ∈ P.capFeasibleProfiles L b ↔ a ∈ P.feasibleProfiles ∧ L (P.aggregate a) ≤ b :=
  Iff.rfl

/-- One cap is a family of caps indexed by `Unit`. -/
theorem jointlyFeasibleProfiles_unit (L : E →ₗ[ℝ] ℝ) (b : ℝ) :
    P.jointlyFeasibleProfiles (fun _ : Unit ↦ L) (fun _ ↦ b) = P.capFeasibleProfiles L b := by
  ext a
  simp [mem_jointlyFeasibleProfiles_iff, mem_capFeasibleProfiles_iff]

theorem mem_capWelfareMaximizers_iff {L : E →ₗ[ℝ] ℝ} {b : ℝ} {a : (i : I) → A i} :
    a ∈ P.capWelfareMaximizers L b ↔
      a ∈ P.capFeasibleProfiles L b ∧ IsMaxOn P.welfare (P.capFeasibleProfiles L b) a :=
  ChoiceFunction.mem_ofValue _

/-- **Supporting price under a cap.** Responses to the price `p + λ • L`, with a nonnegative cap
price `λ` satisfying complementary slackness at a candidate that meets the cap, and a charge `p`
supporting the damage at the candidate's aggregate on a set containing the aggregates of the
cap-feasible profiles, maximize welfare among the cap-feasible profiles. -/
theorem mem_capWelfareMaximizers_of_isPriceResponse {p L : E →ₗ[ℝ] ℝ} {b lam : ℝ}
    {a : (i : I) → A i} {S : Set E} (h : P.IsPriceResponse (p + lam • L) a)
    (hcap : L (P.aggregate a) ≤ b) (hlam : 0 ≤ lam) (hcs : lam * (L (P.aggregate a) - b) = 0)
    (hS : Set.MapsTo P.aggregate (P.capFeasibleProfiles L b) S)
    (hs : SupportsOn S P.damage p (P.aggregate a)) :
    a ∈ P.capWelfareMaximizers L b := by
  have hmem := mem_jointWelfareMaximizers_of_isPriceResponse (K := Unit) (L := fun _ ↦ L)
    (b := fun _ ↦ b) (lam := fun _ ↦ lam) (by simpa using h) (fun _ ↦ hcap) (fun _ ↦ hlam)
    (fun _ ↦ hcs) (fun _ ha' ↦ hS ⟨ha'.1, ha'.2 ()⟩) hs
  rwa [jointWelfareMaximizers, jointlyFeasibleProfiles_unit] at hmem

end Problem

end MathEconLib.Externalities.SupportingPrice
