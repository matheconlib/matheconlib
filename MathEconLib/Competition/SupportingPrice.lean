/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import MathEconLib.Choice.Value
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Supporting prices for an aggregate externality

Firms `i : I` choose actions `a i : A i` in feasible menus `feasible i`, with private benefits
`benefit i`, and each action contributes `contribution i (a i)` to an aggregate in a real vector
space `E` (emissions of several pollutants, or weighted emissions). The social damage depends on
the aggregate. The model is deterministic and price-taking: a linear price `p : E →ₗ[ℝ] ℝ` charges
each firm `p (contribution i x)`, benefits and damage are in common money units, and the charges
are transfers, so welfare is total benefit minus damage.

The main statement, `mem_welfareMaximizers_of_isPriceResponse`, needs no convexity: if every firm's
action is a feasible maximizer of its benefit net of the price (`IsPriceResponse`), and the price
supports the damage at their aggregate on a set containing every attainable aggregate
(`SupportsOn`: the damage lies above the affine function through the aggregate with linear part
`p`), then the profile maximizes welfare over feasible profiles.

Pigou's scalar rule (`MathEconLib.Competition.Pigou`) is the case of one real action per firm on
`Set.Ici 0`, contributions the identity, and `p` multiplication by the charge.
-/

@[expose] public noncomputable section

namespace MathEconLib.Competition.SupportingPrice

open Finset MathEconLib.Choice

/-- The price `p` supports `D` at `z` on `S`: on `S`, `D` lies above `D z + p (· - z)`. -/
def SupportsOn {E : Type*} [AddCommGroup E] [Module ℝ E] (S : Set E) (D : E → ℝ)
    (p : E →ₗ[ℝ] ℝ) (z : E) : Prop :=
  ∀ z' ∈ S, D z + p (z' - z) ≤ D z'

/-- Firms with action types `A i`, feasible menus, private benefits, contributions to an aggregate
in `E`, and a damage depending on the aggregate. -/
structure Problem (I : Type*) (A : I → Type*) (E : Type*) [AddCommGroup E] [Module ℝ E] where
  /-- Feasible actions of firm `i`. -/
  feasible : (i : I) → Set (A i)
  /-- Private benefit of firm `i` from the action `x`. -/
  benefit : (i : I) → A i → ℝ
  /-- Contribution of firm `i`'s action to the aggregate. -/
  contribution : (i : I) → A i → E
  /-- Social damage of the aggregate. -/
  damage : E → ℝ

variable {I : Type*} {A : I → Type*} {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace Problem

variable (P : Problem I A E)

/-- Feasible profiles: every firm takes a feasible action. -/
def feasibleProfiles : Set ((i : I) → A i) := {a | ∀ i, a i ∈ P.feasible i}

variable [Fintype I]

/-- The aggregate of a profile. -/
def aggregate (a : (i : I) → A i) : E := ∑ i, P.contribution i (a i)

/-- Welfare: total private benefit minus the damage of the aggregate. -/
def welfare (a : (i : I) → A i) : ℝ := ∑ i, P.benefit i (a i) - P.damage (P.aggregate a)

/-- Welfare-maximizing profiles: feasible profiles with the greatest welfare. -/
def welfareMaximizers : Set ((i : I) → A i) :=
  ChoiceFunction.ofValue P.welfare P.feasibleProfiles

omit [Fintype I] in
/-- Every firm's action is a feasible maximizer of its benefit net of the price `p`. -/
def IsPriceResponse (p : E →ₗ[ℝ] ℝ) (a : (i : I) → A i) : Prop :=
  ∀ i, a i ∈ ChoiceFunction.ofValue (fun x ↦ P.benefit i x - p (P.contribution i x)) (P.feasible i)

variable {P}

omit [Fintype I] in
theorem isPriceResponse_iff {p : E →ₗ[ℝ] ℝ} {a : (i : I) → A i} :
    P.IsPriceResponse p a ↔ ∀ i, a i ∈ P.feasible i ∧
      IsMaxOn (fun x ↦ P.benefit i x - p (P.contribution i x)) (P.feasible i) (a i) := by
  simp [IsPriceResponse]

theorem mem_welfareMaximizers_iff {a : (i : I) → A i} :
    a ∈ P.welfareMaximizers ↔ a ∈ P.feasibleProfiles ∧ IsMaxOn P.welfare P.feasibleProfiles a :=
  ChoiceFunction.mem_ofValue _

omit [Fintype I] in
theorem IsPriceResponse.mem_feasible {p : E →ₗ[ℝ] ℝ} {a : (i : I) → A i}
    (h : P.IsPriceResponse p a) : a ∈ P.feasibleProfiles :=
  fun i ↦ (isPriceResponse_iff.1 h i).1

omit [Fintype I] in
theorem IsPriceResponse.isMaxOn {p : E →ₗ[ℝ] ℝ} {a : (i : I) → A i}
    (h : P.IsPriceResponse p a) (i : I) :
    IsMaxOn (fun x ↦ P.benefit i x - p (P.contribution i x)) (P.feasible i) (a i) :=
  (isPriceResponse_iff.1 h i).2

/-- The pointwise comparison behind the supporting-price theorem: a feasible profile `a'` has no
more welfare than a response `a` to the price `p` as soon as the damage lies above
`D (aggregate a) + p (· - aggregate a)` at the aggregate of `a'`. -/
theorem welfare_le_of_isPriceResponse {p : E →ₗ[ℝ] ℝ} {a a' : (i : I) → A i}
    (h : P.IsPriceResponse p a) (ha' : a' ∈ P.feasibleProfiles)
    (hs : P.damage (P.aggregate a) + p (P.aggregate a' - P.aggregate a) ≤
      P.damage (P.aggregate a')) :
    P.welfare a' ≤ P.welfare a := by
  have hB := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ h.isMaxOn i (ha' i)
  simp only [sum_sub_distrib] at hB
  rw [map_sub] at hs
  simp only [welfare, aggregate, map_sum] at hs hB ⊢
  linarith

/-- **Supporting-price theorem.** Responses to a price that supports the damage at their aggregate,
on a set containing every attainable aggregate, maximize welfare over feasible profiles. -/
theorem mem_welfareMaximizers_of_isPriceResponse {p : E →ₗ[ℝ] ℝ} {a : (i : I) → A i}
    {S : Set E} (h : P.IsPriceResponse p a)
    (hS : ∀ a' ∈ P.feasibleProfiles, P.aggregate a' ∈ S)
    (hs : SupportsOn S P.damage p (P.aggregate a)) :
    a ∈ P.welfareMaximizers := by
  refine mem_welfareMaximizers_iff.2 ⟨h.mem_feasible, fun a' ha' ↦ ?_⟩
  have hB := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ h.isMaxOn i (ha' i)
  simp only [sum_sub_distrib] at hB
  have := hs _ (hS a' ha')
  rw [map_sub] at this
  change P.welfare a' ≤ P.welfare a
  simp only [welfare, aggregate, map_sum] at this hB ⊢
  linarith

end Problem

end MathEconLib.Competition.SupportingPrice
