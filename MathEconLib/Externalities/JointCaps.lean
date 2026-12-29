/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import MathEconLib.Externalities.SupportingPrice

import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Finitely many shared linear caps on the aggregate

A supporting-price problem (`MathEconLib.Externalities.SupportingPrice`) with a finite family of
shared constraints: for each `k` in a finite type `K`, a linear functional `L k : E →ₗ[ℝ] ℝ` of the
aggregate is capped, `L k (aggregate a) ≤ b k` (the loads of the links of a network, several
pollutants under separate caps). Welfare is maximized over the *jointly feasible* profiles, those
that are privately feasible and meet every cap (`jointlyFeasibleProfiles`).

The firms face the price `p + ∑ k, λ k • L k`: the damage charge `p` and a nonnegative price `λ k`
on each capped quantity. If the candidate meets every cap, `L k z⋆ ≤ b k` with `z⋆` its
aggregate, each `λ k` satisfies complementary slackness there, `λ k * (L k z⋆ - b k) = 0`, and
`p` supports the damage at `z⋆` on a set
containing the aggregates of the jointly feasible profiles, then the responses maximize welfare
among the jointly feasible profiles (`mem_jointWelfareMaximizers_of_isPriceResponse`).

Proof: for a jointly feasible aggregate `z`, each cap and its complementary slackness give
`λ k * L k z ≤ λ k * b k = λ k * L k z⋆`; summing, `∑ k, λ k * L k (z - z⋆) ≤ 0`. So the combined
price supports the damage at `z⋆` on the comparison domain wherever `p` does, and the pointwise
comparison `welfare_le_of_isPriceResponse` applies. The multipliers are hypotheses; their
existence is not covered. The one-cap theorem of `MathEconLib.Externalities.Cap` is the case
`K = Unit`.

As in the supporting-price module, the model is deterministic and price-taking, benefits and
damage are in common money units, and cap charges are signed transfers, left out of welfare.
-/

@[expose] public noncomputable section

namespace MathEconLib.Externalities.SupportingPrice

open Finset MathEconLib.Choice

variable {I : Type*} {A : I → Type*} {E : Type*} [AddCommGroup E] [Module ℝ E]
  {K : Type*}

namespace Problem

variable (P : Problem I A E) [Fintype I]

/-- Profiles that are privately feasible and meet every cap `L k (aggregate a) ≤ b k`. -/
def jointlyFeasibleProfiles (L : K → E →ₗ[ℝ] ℝ) (b : K → ℝ) : Set ((i : I) → A i) :=
  P.feasibleProfiles ∩ {a | ∀ k, L k (P.aggregate a) ≤ b k}

/-- Welfare-maximizing profiles under the caps: jointly feasible profiles with the greatest
welfare. -/
def jointWelfareMaximizers (L : K → E →ₗ[ℝ] ℝ) (b : K → ℝ) : Set ((i : I) → A i) :=
  ChoiceFunction.ofValue P.welfare (P.jointlyFeasibleProfiles L b)

variable {P}

theorem mem_jointlyFeasibleProfiles_iff {L : K → E →ₗ[ℝ] ℝ} {b : K → ℝ} {a : (i : I) → A i} :
    a ∈ P.jointlyFeasibleProfiles L b ↔ a ∈ P.feasibleProfiles ∧ ∀ k, L k (P.aggregate a) ≤ b k :=
  Iff.rfl

theorem mem_jointWelfareMaximizers_iff {L : K → E →ₗ[ℝ] ℝ} {b : K → ℝ} {a : (i : I) → A i} :
    a ∈ P.jointWelfareMaximizers L b ↔
      a ∈ P.jointlyFeasibleProfiles L b ∧ IsMaxOn P.welfare (P.jointlyFeasibleProfiles L b) a :=
  ChoiceFunction.mem_ofValue _

/-- **Supporting price under finitely many caps.** Responses to the price `p + ∑ k, λ k • L k`,
with nonnegative cap prices satisfying complementary slackness at a candidate that meets every
cap, and a charge `p` supporting the damage at the candidate's aggregate on a set containing the
aggregates of the jointly feasible profiles, maximize welfare among the jointly feasible
profiles. -/
theorem mem_jointWelfareMaximizers_of_isPriceResponse [Fintype K] {p : E →ₗ[ℝ] ℝ}
    {L : K → E →ₗ[ℝ] ℝ} {b lam : K → ℝ} {a : (i : I) → A i} {S : Set E}
    (h : P.IsPriceResponse (p + ∑ k, lam k • L k) a) (hcap : ∀ k, L k (P.aggregate a) ≤ b k)
    (hlam : ∀ k, 0 ≤ lam k) (hcs : ∀ k, lam k * (L k (P.aggregate a) - b k) = 0)
    (hS : Set.MapsTo P.aggregate (P.jointlyFeasibleProfiles L b) S)
    (hs : SupportsOn S P.damage p (P.aggregate a)) :
    a ∈ P.jointWelfareMaximizers L b := by
  refine mem_jointWelfareMaximizers_iff.2 ⟨⟨h.mem_feasible, hcap⟩, fun a' ha' ↦ ?_⟩
  have hsupp := hs _ (hS ha')
  -- each cap price weighs the comparison's capped quantity no more than the candidate's
  have hk (k : K) : lam k * L k (P.aggregate a') ≤ lam k * L k (P.aggregate a) := by
    have h₁ := mul_le_mul_of_nonneg_left (ha'.2 k) (hlam k)
    have h₂ := hcs k
    rw [mul_sub, sub_eq_zero] at h₂
    exact h₁.trans_eq h₂.symm
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ univ) ↦ hk k
  apply welfare_le_of_isPriceResponse h ha'.1
  simp only [map_sub, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul] at hsupp ⊢
  linarith

end Problem

end MathEconLib.Externalities.SupportingPrice
