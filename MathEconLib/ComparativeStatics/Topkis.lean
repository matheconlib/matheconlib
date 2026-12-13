/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.ComparativeStatics.MilgromShannon

/-!
# Cardinal conditions for monotone comparative statics

Topkis (1978) gives cardinal conditions for maximizers to rise with a parameter: the objective is
supermodular in the action and has increasing differences in the action and the parameter.
Milgrom and Shannon (1994) replace them by the ordinal conditions `Quasisupermodular` and
`SingleCrossing` of `MathEconLib.ComparativeStatics.MilgromShannon`. This file shows that the
cardinal conditions imply the ordinal ones, and composes the implications with the sufficiency
half of Milgrom and Shannon (1994, Theorem 4) in `MilgromShannon`.

Values lie in an ordered cancellative additive commutative monoid, such as `ℝ` or `ℤ`.
Supermodularity of `u : X → V` on a lattice `X` is the inequality
`u x + u y ≤ u (x ⊔ y) + u (x ⊓ y)`, and `f : X → T → V` has increasing differences when
`f y t + f x t' ≤ f y t' + f x t` for `x ≤ y` and `t ≤ t'`. When `V` is an ordered additive group,
this says `f y t - f x t ≤ f y t' - f x t'`. Both conditions are stated as hypotheses, in the
additive form already used in `MathEconLib.Matching.Contracts.RosterSupermodular`; this file
introduces no new definitions.

## Main statements

* `quasisupermodular_ofUtility_of_supermodular`: a supermodular objective is quasisupermodular.
* `singleCrossing_ofUtility_of_increasingDifferences`: increasing differences give the single
  crossing property.
* `increasingDifferences_of_supermodular_prod`: supermodularity on the product lattice `X × T`
  gives increasing differences.
* `strongSetLE_ofValue_of_supermodular`: under supermodularity in the action and increasing
  differences, maximizers rise in the strong set order with the parameter and the feasible set.
* `strongSetLE_ofValue_of_supermodular_prod`: the same conclusion from supermodularity on
  `X × T`.
* `monotone_of_ofValue_eq_singleton_of_supermodular`: unique maximizers rise with the parameter.

## Implementation notes

As in `MilgromShannon`, maximizers are the greatest feasible alternatives, ties are retained, and
existence is not assumed: the conclusions hold trivially when a set of maximizers is empty. Only
the sufficiency half of Milgrom and Shannon (1994, Theorem 4) is used, so completeness plays no
role beyond the totality that values in `V` may or may not have.

The implications are one-way. Quasisupermodularity and single crossing are ordinal: they survive
strictly increasing transformations of the objective, which supermodularity and increasing
differences need not. The test file `MathEconLibTest/ComparativeStatics/Topkis.lean` gives a
family with the single crossing property but without increasing differences.

`singleCrossing_ofUtility_of_increasingDifferences` proves both clauses of `SingleCrossing`,
including its `strict` clause. It does not prove the paper's separate *strict* single crossing
property, which is not formalized in `MilgromShannon`; strict single crossing would need strictly
increasing differences.

## References

Donald M. Topkis (1978), *Minimizing a Submodular Function on a Lattice*, *Operations Research*
**26**(2), 305–321. [DOI: 10.1287/opre.26.2.305](https://doi.org/10.1287/opre.26.2.305).

Paul Milgrom and Chris Shannon (1994), *Monotone Comparative Statics*, *Econometrica* **62**(1),
157–180. [DOI: 10.2307/2951479](https://doi.org/10.2307/2951479).

The ordinal results used here are in `MathEconLib.ComparativeStatics.MilgromShannon`, by Arthur
Freitas Ramos, David Barros Hulak, and Ruy Jose Guerra Barretto de Queiroz.

## Tags

monotone comparative statics, supermodularity, increasing differences, Topkis
-/

@[expose] public section

namespace MathEconLib.ComparativeStatics

open Preferences Choice

variable {X T V : Type*} [AddCommMonoid V] [PartialOrder V] [IsOrderedCancelAddMonoid V]

/-- A supermodular objective is quasisupermodular: from `u x + u y ≤ u (x ⊔ y) + u (x ⊓ y)`, a
weak (strict) gain from `x ⊓ y` to `x` gives a weak (strict) gain from `y` to `x ⊔ y`. -/
theorem quasisupermodular_ofUtility_of_supermodular [Lattice X] {u : X → V}
    (hu : ∀ x y, u x + u y ≤ u (x ⊔ y) + u (x ⊓ y)) :
    Quasisupermodular (Preference.ofUtility u) := by
  rw [quasisupermodular_ofUtility_iff]
  refine ⟨fun x y h ↦ ?_, fun x y h ↦ ?_⟩
  · refine le_of_add_le_add_left (a := u (x ⊓ y)) ?_
    calc u (x ⊓ y) + u y ≤ u x + u y := by gcongr
      _ ≤ u (x ⊔ y) + u (x ⊓ y) := hu x y
      _ = u (x ⊓ y) + u (x ⊔ y) := add_comm _ _
  · refine lt_of_add_lt_add_left (a := u (x ⊓ y)) ?_
    calc u (x ⊓ y) + u y < u x + u y := by gcongr
      _ ≤ u (x ⊔ y) + u (x ⊓ y) := hu x y
      _ = u (x ⊓ y) + u (x ⊔ y) := add_comm _ _

/-- Increasing differences give the single crossing property: if `x ≤ y`, `t ≤ t'`, and
`f y t + f x t' ≤ f y t' + f x t`, then a weak (strict) preference for `y` over `x` at `t`
persists at `t'`. -/
theorem singleCrossing_ofUtility_of_increasingDifferences [Preorder X] [Preorder T]
    {f : X → T → V}
    (hf : ∀ ⦃x y : X⦄ ⦃t t' : T⦄, x ≤ y → t ≤ t' → f y t + f x t' ≤ f y t' + f x t) :
    SingleCrossing fun t ↦ Preference.ofUtility (f · t) := by
  rw [singleCrossing_ofUtility_iff]
  refine ⟨fun x y t t' hxy ht h ↦ ?_, fun x y t t' hxy ht h ↦ ?_⟩
  · refine le_of_add_le_add_right (a := f x t) ?_
    calc f x t' + f x t = f x t + f x t' := add_comm _ _
      _ ≤ f y t + f x t' := by gcongr
      _ ≤ f y t' + f x t := hf hxy ht
  · refine lt_of_add_lt_add_right (a := f x t) ?_
    calc f x t' + f x t = f x t + f x t' := add_comm _ _
      _ < f y t + f x t' := by gcongr
      _ ≤ f y t' + f x t := hf hxy ht

omit [IsOrderedCancelAddMonoid V] in
/-- Supermodularity on the product lattice `X × T` gives increasing differences in `(x; t)`. -/
theorem increasingDifferences_of_supermodular_prod [Lattice X] [Lattice T] {g : X × T → V}
    (hg : ∀ p q, g p + g q ≤ g (p ⊔ q) + g (p ⊓ q)) ⦃x y : X⦄ ⦃t t' : T⦄ (hxy : x ≤ y)
    (ht : t ≤ t') : g (y, t) + g (x, t') ≤ g (y, t') + g (x, t) := by
  have h := hg (y, t) (x, t')
  rwa [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.mpr hxy, sup_eq_right.mpr ht,
    inf_eq_right.mpr hxy, inf_eq_left.mpr ht] at h

section Lattice

variable [Lattice X] [Preorder T]

/-- **Topkis's theorem via Milgrom and Shannon.** If `f · t` is supermodular for every `t` and
`f` has increasing differences, then maximizers rise in the strong set order as the parameter and
the feasible set rise. Existence of maximizers is not assumed. -/
theorem strongSetLE_ofValue_of_supermodular {f : X → T → V}
    (hsup : ∀ t x y, f x t + f y t ≤ f (x ⊔ y) t + f (x ⊓ y) t)
    (hid : ∀ ⦃x y : X⦄ ⦃t t' : T⦄, x ≤ y → t ≤ t' → f y t + f x t' ≤ f y t' + f x t)
    {t t' : T} (ht : t ≤ t') {S S' : Set X} (hS : StrongSetLE S S') :
    StrongSetLE (ChoiceFunction.ofValue (f · t) S) (ChoiceFunction.ofValue (f · t') S') :=
  strongSetLE_ofValue (fun t ↦ quasisupermodular_ofUtility_of_supermodular (hsup t))
    (singleCrossing_ofUtility_of_increasingDifferences hid) ht hS

/-- Under supermodularity in the action and increasing differences, suppose every feasible set
`S t` has the unique maximizer `x t`, and the feasible sets rise in the strong set order with the
parameter. Then `x` is monotone. -/
theorem monotone_of_ofValue_eq_singleton_of_supermodular {f : X → T → V}
    (hsup : ∀ t x y, f x t + f y t ≤ f (x ⊔ y) t + f (x ⊓ y) t)
    (hid : ∀ ⦃x y : X⦄ ⦃t t' : T⦄, x ≤ y → t ≤ t' → f y t + f x t' ≤ f y t' + f x t)
    {S : T → Set X} (hS : ∀ ⦃t t' : T⦄, t ≤ t' → StrongSetLE (S t) (S t')) {x : T → X}
    (hx : ∀ t, ChoiceFunction.ofValue (f · t) (S t) = {x t}) : Monotone x :=
  monotone_of_maximizers_eq_singleton
    (fun t ↦ quasisupermodular_ofUtility_of_supermodular (hsup t))
    (singleCrossing_ofUtility_of_increasingDifferences hid) hS hx

end Lattice

/-- **Topkis's theorem for a jointly supermodular objective.** If `g` is supermodular on the
product lattice `X × T`, then maximizers of `g (·, t)` rise in the strong set order as the
parameter and the feasible set rise. Existence of maximizers is not assumed. -/
theorem strongSetLE_ofValue_of_supermodular_prod [Lattice X] [Lattice T] {g : X × T → V}
    (hg : ∀ p q, g p + g q ≤ g (p ⊔ q) + g (p ⊓ q)) {t t' : T} (ht : t ≤ t') {S S' : Set X}
    (hS : StrongSetLE S S') :
    StrongSetLE (ChoiceFunction.ofValue (fun x ↦ g (x, t)) S)
      (ChoiceFunction.ofValue (fun x ↦ g (x, t')) S') := by
  refine strongSetLE_ofValue_of_supermodular (f := fun x t ↦ g (x, t)) (fun t x y ↦ ?_)
    (fun _ _ _ _ hxy ht ↦ increasingDifferences_of_supermodular_prod hg hxy ht) ht hS
  simpa only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_idem, inf_idem] using hg (x, t) (y, t)

end MathEconLib.ComparativeStatics
