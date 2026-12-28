/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import MathEconLib.Competition.SupportingPrice
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Convex.Deriv

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Pigouvian taxation of a production externality

Agents `i : I` choose nonnegative levels `e i` of an activity, with private benefit `benefit i`,
and the activity contributes to an aggregate externality: the damage `damage` depends on the total
`∑ i, e i`. The running example, whose vocabulary the names below follow, is firms choosing their
emissions; a decreasing damage describes a positive spillover. Several goods, weights and other
menus of actions are in `MathEconLib.Competition.SupportingPrice`, of which this module is the
scalar case. The model is deterministic and price-taking:
each firm takes the per-unit charge `τ` as given, and benefits and damage are measured in the
same money units. Tax receipts are transfers between firms and the public budget, so they cancel
in welfare, which is total benefit minus damage and does not subtract tax payments. The charge
is any real number; a negative charge is a subsidy, and no sign or monotonicity assumption is
needed.

Under the charge `τ`, each firm's emission is a feasible maximizer (`ChoiceFunction.ofValue`) of
`benefit i x - τ * x` over `x ≥ 0`; the charge is the same for every deviation. Welfare
optimality is likewise membership in the maximizers of welfare on the feasible profiles, so it
asserts feasibility of the candidate.

The reusable step, `mem_welfareMaximizers_of_isTaxResponse`, needs no concavity: if the charge
supports the damage at the candidate total (`SupportsDamageAt`: the damage lies above the line
of slope `τ` through that total, on nonnegative totals), then a profile of optimal responses is
welfare maximizing. Under convexity, the derivative of the damage within `Set.Ici 0` at the
candidate total is such a charge (`supportsDamageAt_of_hasDerivWithinAt`), which gives Pigou's
rule `mem_welfareMaximizers_of_pigou`. The
boundary case of zero total emissions is covered by taking the derivative within `Set.Ici 0`.

The converse, `isTaxResponse_of_mem_welfareMaximizers`, needs concave benefits instead of a convex
damage: a welfare-maximizing profile is a response to the charge equal to the derivative of the
damage within `Set.Ici 0` at its own total. The charge is evaluated at the candidate and stays
fixed across deviations. With both hypotheses, `isTaxResponse_derivWithin_iff` states the
equivalence.

The definitions and the main step are the scalar case of `MathEconLib.Competition.SupportingPrice`:
`toProblem` sees each firm's emission as an action in `Set.Ici 0` contributing itself to the total,
and `charge τ` is the price `T ↦ τ * T`.

Permits and uncertainty are not covered here; see #356.

## References

A. C. Pigou (1932), *The Economics of Welfare*, 4th ed., Macmillan, Part II, ch. IX,
« Divergences between marginal social net product and marginal private net product »
(1st ed. 1920), <https://www.econlib.org/library/NPDBooks/Pigou/pgEW.html>. Pigou argues in
terms of marginal net products; the support formulation and the convexity hypothesis here are
this module's.
-/

@[expose] public noncomputable section

namespace MathEconLib.Competition.Pigou

open Finset Set Filter Topology MathEconLib.Choice

/-- A convex function with derivative `τ` within `Set.Ici 0` at a nonnegative point `S` lies
above the line of slope `τ` through `(S, D S)` on `Set.Ici 0`. -/
private theorem le_of_hasDerivWithinAt {D : ℝ → ℝ} {τ S T : ℝ} (hD : ConvexOn ℝ (Ici 0) D)
    (hS : 0 ≤ S) (hd : HasDerivWithinAt D τ (Ici 0) S) (hT : 0 ≤ T) :
    D S + τ * (T - S) ≤ D T := by
  rcases lt_trichotomy S T with hST | rfl | hTS
  · have := hD.le_slope_of_hasDerivWithinAt hS hT hST hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 hST)] at this
    linarith
  · simp
  · have := hD.slope_le_of_hasDerivWithinAt hT hS hTS hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 hTS)] at this
    linarith

/-- If moving one firm's emission from `y` to `z` never raises `B z - D (S - y + z)` above its
value at `y`, with `B` concave and `D` differentiable within `Set.Ici 0` at `S`, then `y` maximizes
`B x - τ * x` on `Set.Ici 0`, where `τ` is that derivative. -/
private theorem sub_mul_le_of_forall_le {B D : ℝ → ℝ} {τ S x y : ℝ} (hB : ConcaveOn ℝ (Ici 0) B)
    (hy : 0 ≤ y) (hx : 0 ≤ x) (hR : 0 ≤ S - y) (hd : HasDerivWithinAt D τ (Ici 0) S)
    (hmax : ∀ z, 0 ≤ z → B z - D (S - y + z) ≤ B y - D S) :
    B x - τ * x ≤ B y - τ * y := by
  have hz (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : 0 ≤ (1 - t) * y + t * x :=
    add_nonneg (mul_nonneg (by linarith [ht.2]) hy) (mul_nonneg ht.1.le hx)
  -- along the segment from `y` to `x`, concavity and `hmax` bound the damage increment
  have hkey (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      B x - B y ≤ (D (S + t * (x - y)) - D S) / t := by
    have hc := hB.2 (mem_Ici.2 hy) (mem_Ici.2 hx) (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t)
      ht.1.le (by ring)
    simp only [smul_eq_mul] at hc
    have hm := hmax _ (hz t ht)
    rw [show S - y + ((1 - t) * y + t * x) = S + t * (x - y) by ring] at hm
    rw [le_div_iff₀ ht.1]
    linear_combination hc + hm
  -- `t ↦ D (S + t (x - y))` has derivative `τ (x - y)` at `0` from the right
  have hg : HasDerivWithinAt (fun t ↦ D (S + t * (x - y))) (τ * (x - y)) (Ioi 0) 0 := by
    have hlin : HasDerivWithinAt (fun t : ℝ ↦ S + t * (x - y)) (x - y) (Icc 0 1) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (x - y)).const_add S).hasDerivWithinAt
    refine HasDerivWithinAt.mono_of_mem_nhdsWithin
      (HasDerivWithinAt.comp_of_eq (hh₂ := hd) (hh := hlin) (hst := fun t ht ↦ ?_) (hy := by simp))
      (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self)
    rw [Set.mem_Ici, show S + t * (x - y) = S - y + ((1 - t) * y + t * x) by ring]
    exact add_nonneg hR (add_nonneg (mul_nonneg (by linarith [ht.2]) hy) (mul_nonneg ht.1 hx))
  have hle : B x - B y ≤ τ * (x - y) := by
    have hT := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 hg
    refine ge_of_tendsto hT ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    simpa [slope_def_field] using hkey t ht
  linear_combination hle

/-- Firms with private benefits from emissions, and a damage depending on total emissions. -/
structure Problem (I : Type*) where
  /-- Private benefit of firm `i` from emitting `x`. -/
  benefit : I → ℝ → ℝ
  /-- Social damage of total emissions. -/
  damage : ℝ → ℝ

/-- Feasible emission profiles: every firm emits a nonnegative amount. -/
def feasibleProfiles (I : Type*) : Set (I → ℝ) := {e | ∀ i, 0 ≤ e i}

/-- The price of a per-unit charge `τ` on total emissions. -/
def charge (τ : ℝ) : ℝ →ₗ[ℝ] ℝ := τ • LinearMap.id

@[simp] theorem charge_apply (τ T : ℝ) : charge τ T = τ * T := rfl

variable {I : Type*} [Fintype I] (P : Problem I)

namespace Problem

omit [Fintype I] in
/-- The scalar problem as a supporting-price problem: one emission level in `Set.Ici 0` per firm,
contributing itself to the total. -/
def toProblem : SupportingPrice.Problem I (fun _ ↦ ℝ) ℝ where
  feasible _ := Ici 0
  benefit := P.benefit
  contribution _ := id
  damage := P.damage

/-- Welfare: total private benefit minus the damage of total emissions. -/
def welfare : (I → ℝ) → ℝ := P.toProblem.welfare

omit [Fintype I] in
/-- Every firm's emission is a feasible maximizer of its benefit net of the charge `τ`. -/
def IsTaxResponse (τ : ℝ) (e : I → ℝ) : Prop := P.toProblem.IsPriceResponse (charge τ) e

/-- Welfare-maximizing profiles: feasible profiles with the greatest welfare. -/
def welfareMaximizers : Set (I → ℝ) := P.toProblem.welfareMaximizers

/-- The charge `τ` supports the damage at total `S`: on nonnegative totals, the damage lies above
the line of slope `τ` through `(S, damage S)`. -/
def SupportsDamageAt (τ S : ℝ) : Prop := SupportingPrice.SupportsOn (Ici 0) P.damage (charge τ) S

variable {P}

omit [Fintype I] in
theorem isTaxResponse_iff {τ : ℝ} {e : I → ℝ} :
    P.IsTaxResponse τ e ↔
      ∀ i, 0 ≤ e i ∧ IsMaxOn (fun x ↦ P.benefit i x - τ * x) (Ici 0) (e i) := by
  simp [IsTaxResponse, SupportingPrice.Problem.isPriceResponse_iff, toProblem]

theorem mem_welfareMaximizers_iff {e : I → ℝ} :
    e ∈ P.welfareMaximizers ↔
      e ∈ feasibleProfiles I ∧ IsMaxOn P.welfare (feasibleProfiles I) e :=
  SupportingPrice.Problem.mem_welfareMaximizers_iff

omit [Fintype I] in
theorem supportsDamageAt_iff {τ S : ℝ} :
    P.SupportsDamageAt τ S ↔ ∀ T, 0 ≤ T → P.damage S + τ * (T - S) ≤ P.damage T :=
  Iff.rfl

omit [Fintype I] in
theorem IsTaxResponse.mem_feasible {τ : ℝ} {e : I → ℝ} (h : P.IsTaxResponse τ e) :
    e ∈ feasibleProfiles I :=
  fun i ↦ (isTaxResponse_iff.1 h i).1

omit [Fintype I] in
theorem IsTaxResponse.isMaxOn {τ : ℝ} {e : I → ℝ} (h : P.IsTaxResponse τ e) (i : I) :
    IsMaxOn (fun x ↦ P.benefit i x - τ * x) (Ici 0) (e i) :=
  (isTaxResponse_iff.1 h i).2

/-- Optimal responses to a charge that supports the damage at their total are feasible and
maximise welfare over feasible profiles. No concavity or differentiability is needed. -/
theorem mem_welfareMaximizers_of_isTaxResponse {τ : ℝ} {e : I → ℝ} (h : P.IsTaxResponse τ e)
    (hs : P.SupportsDamageAt τ (∑ i, e i)) :
    e ∈ P.welfareMaximizers :=
  SupportingPrice.Problem.mem_welfareMaximizers_of_isPriceResponse h
    (fun _ ha' ↦ sum_nonneg fun i _ ↦ ha' i) hs

omit [Fintype I] in
/-- A convex damage, with derivative `τ` within `Set.Ici 0` at a nonnegative total `S`, is
supported at `S` by the charge `τ`. -/
theorem supportsDamageAt_of_hasDerivWithinAt {τ S : ℝ} (hD : ConvexOn ℝ (Ici 0) P.damage)
    (hS : 0 ≤ S) (hd : HasDerivWithinAt P.damage τ (Ici 0) S) : P.SupportsDamageAt τ S :=
  fun _ hT ↦ le_of_hasDerivWithinAt hD hS hd hT

/-- **Pigou's rule.** With a convex damage, differentiable within `Set.Ici 0` at the candidate
total, optimal responses to a charge equal to the marginal damage at that total are feasible and
maximise welfare. -/
theorem mem_welfareMaximizers_of_pigou {e : I → ℝ} (hD : ConvexOn ℝ (Ici 0) P.damage)
    (hd : DifferentiableWithinAt ℝ P.damage (Ici 0) (∑ i, e i))
    (h : P.IsTaxResponse (derivWithin P.damage (Ici 0) (∑ i, e i)) e) :
    e ∈ P.welfareMaximizers :=
  mem_welfareMaximizers_of_isTaxResponse h <|
    supportsDamageAt_of_hasDerivWithinAt hD (sum_nonneg fun i _ ↦ h.mem_feasible i)
      hd.hasDerivWithinAt

/-- **Converse of Pigou's rule.** With concave benefits and a damage with derivative `τ` within
`Set.Ici 0` at the candidate total, a welfare-maximizing profile is a response to the charge `τ`.
No convexity of the damage is needed. -/
theorem isTaxResponse_of_mem_welfareMaximizers {τ : ℝ} {e : I → ℝ}
    (hB : ∀ i, ConcaveOn ℝ (Ici 0) (P.benefit i))
    (hd : HasDerivWithinAt P.damage τ (Ici 0) (∑ i, e i)) (he : e ∈ P.welfareMaximizers) :
    P.IsTaxResponse τ e := by
  classical
  obtain ⟨hfeas, hmax⟩ := mem_welfareMaximizers_iff.1 he
  refine isTaxResponse_iff.2 fun i ↦ ⟨hfeas i, fun x (hx : 0 ≤ x) ↦ ?_⟩
  -- split every sum into firm `i` and the others
  have hsplit (a : I → ℝ) (g : I → ℝ → ℝ) (ha : ∀ j, j ≠ i → a j = e j) :
      ∑ j, g j (a j) = g i (a i) + ∑ j ∈ univ.erase i, g j (e j) := by
    rw [← add_sum_erase _ _ (mem_univ i)]
    exact congrArg _ (sum_congr rfl fun j hj ↦ by rw [ha j (ne_of_mem_erase hj)])
  have hS := hsplit e (fun _ x ↦ x) fun _ _ ↦ rfl
  refine sub_mul_le_of_forall_le (hB i) (hfeas i) hx ?_ hd fun z hz ↦ ?_
  · rw [hS, add_sub_cancel_left]
    exact sum_nonneg fun j _ ↦ hfeas j
  have hw := hmax <|
    (Function.forall_update_iff e (a := i) fun _ y ↦ 0 ≤ y).2 ⟨hz, fun j _ ↦ hfeas j⟩
  change ∑ j, P.benefit j (Function.update e i z j) -
      P.damage (∑ j, Function.update e i z j) ≤
    ∑ j, P.benefit j (e j) - P.damage (∑ j, e j) at hw
  have hu (j : I) (hj : j ≠ i) := Function.update_of_ne hj z e
  rw [hsplit _ P.benefit hu, hsplit _ (fun _ x ↦ x) hu, hsplit e P.benefit fun _ _ ↦ rfl, hS,
    Function.update_self] at hw
  rw [hS, show e i + ∑ j ∈ univ.erase i, e j - e i + z = z + ∑ j ∈ univ.erase i, e j by ring]
  linarith

/-- **Pigou's rule as an equivalence.** With concave benefits and a convex damage, differentiable
within `Set.Ici 0` at the candidate total, a profile is a response to the marginal damage at its
total exactly when it maximizes welfare. -/
theorem isTaxResponse_derivWithin_iff {e : I → ℝ} (hB : ∀ i, ConcaveOn ℝ (Ici 0) (P.benefit i))
    (hD : ConvexOn ℝ (Ici 0) P.damage)
    (hd : DifferentiableWithinAt ℝ P.damage (Ici 0) (∑ i, e i)) :
    P.IsTaxResponse (derivWithin P.damage (Ici 0) (∑ i, e i)) e ↔ e ∈ P.welfareMaximizers :=
  ⟨mem_welfareMaximizers_of_pigou hD hd,
    isTaxResponse_of_mem_welfareMaximizers hB hd.hasDerivWithinAt⟩

end Problem

end MathEconLib.Competition.Pigou
