/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import MathEconLib.Competition.SupportingPrice

import Mathlib.Tactic.Linarith

/-!
# A linear cap on the aggregate

A supporting-price problem (`MathEconLib.Competition.SupportingPrice`) with one shared constraint:
a linear functional `L : E →ₗ[ℝ] ℝ` of the aggregate is capped, `L (aggregate a) ≤ b` (a cap on
total emissions, or on a weighted total). Welfare is now maximized over the profiles that are
privately feasible and meet the cap (`capFeasibleProfiles`), and the candidate's feasibility, cap
included, stays explicit.

The firms face the price `p + λ • L`: the damage charge `p` and a cap price `λ ≥ 0` on the capped
quantity (a permit price). If the cap price satisfies complementary slackness at the candidate,
`λ * (L z⋆ - b) = 0` with `z⋆` its aggregate, and `p` supports the damage at `z⋆` on a set
containing the aggregates of the cap-feasible profiles, then the responses maximize welfare among
the cap-feasible profiles (`mem_capWelfareMaximizers_of_isPriceResponse`). The proof applies the
pointwise comparison of the supporting-price theorem to the locally updated damage
`D z + λ * (L z - b)`, which `p + λ • L` supports wherever `p` supports `D`; feasibility and
complementary slackness carry the comparison back to the cap-feasible profiles. The support set is
explicit, so the statement covers both support on all privately attainable aggregates and support
on the cap-feasible ones only.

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

namespace MathEconLib.Competition.SupportingPrice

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
  refine mem_capWelfareMaximizers_iff.2 ⟨⟨h.mem_feasible, hcap⟩, fun a' ⟨ha', ha'b⟩ ↦ ?_⟩
  have hsupp := hs _ (hS ⟨ha', ha'b⟩)
  -- the pointwise comparison for the locally updated damage `D z + λ * (L z - b)`
  have hcmp := welfare_le_of_isPriceResponse
    (P := { P with damage := fun z ↦ P.damage z + lam * (L z - b) }) h ha' (by
      change P.damage (P.aggregate a) + lam * (L (P.aggregate a) - b) +
          (p + lam • L) (P.aggregate a' - P.aggregate a) ≤
        P.damage (P.aggregate a') + lam * (L (P.aggregate a') - b)
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, map_sub] at hsupp ⊢
      linarith)
  change ∑ i, P.benefit i (a' i) - (P.damage (P.aggregate a') + lam * (L (P.aggregate a') - b)) ≤
    ∑ i, P.benefit i (a i) - (P.damage (P.aggregate a) + lam * (L (P.aggregate a) - b)) at hcmp
  change P.welfare a' ≤ P.welfare a
  unfold welfare totalBenefit
  linarith [mul_nonpos_of_nonneg_of_nonpos hlam (sub_nonpos.2 ha'b)]

end Problem

end MathEconLib.Competition.SupportingPrice
