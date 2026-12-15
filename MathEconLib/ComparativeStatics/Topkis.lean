/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.ComparativeStatics.MilgromShannon
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr

/-!
# The cardinal Topkis bridge to Milgrom–Shannon

Topkis (1978) proved monotone comparative statics from cardinal hypotheses: the objective is
supermodular in the action and has increasing differences in the action and the parameter.
Milgrom and Shannon (1994) weakened those hypotheses to the ordinal quasisupermodularity and
single crossing conditions formalized in `MathEconLib.ComparativeStatics.MilgromShannon`
(Ramos, Hulak, and Queiroz). This file formalizes the bridge between the two: the cardinal
hypotheses imply the ordinal ones, so Topkis's conclusion is the sufficiency half of
Milgrom–Shannon applied to value-induced preferences. The Milgrom–Shannon characterization
itself is not reproved or modified here.

## Main definitions

* `Supermodular u`: `u x + u y ≤ u (x ⊓ y) + u (x ⊔ y)` for all actions `x y`.
* `IncreasingDifferences f`: for actions `x ≤ y` and parameters `t ≤ t'`, the cross sum
  `f x t' + f y t` is at most `f x t + f y t'`. When values lie in an ordered additive group
  this is the gain form `f y t - f x t ≤ f y t' - f x t'` (`increasingDifferences_iff`).

## Main statements

* `Supermodular.quasisupermodular`: a supermodular objective induces a quasisupermodular
  preference, in both the weak and the strict clause.
* `IncreasingDifferences.singleCrossing`: increasing differences imply the single crossing
  property, in both the weak and the strict clause.
* `Supermodular.increasingDifferences_prod`: supermodularity on the product lattice `X × T`
  gives increasing differences in `(x; t)`, and each slice `g (·, t)` is supermodular
  (`Supermodular.supermodular_prod_slice`).
* `strongSetLE_ofValue_of_supermodular_of_increasingDifferences`: Topkis's conclusion —
  maximizers rise in the strong set order as the parameter and the feasible set rise.
* `strongSetLE_ofValue_of_supermodular_prod`: the same conclusion from joint supermodularity
  on `X × T` alone.
* `monotone_of_maximizers_eq_singleton_of_cardinal` and
  `monotone_of_maximizers_eq_singleton_of_supermodular_prod`: unique maximizers rise with the
  parameter, from the two cardinal hypotheses or from joint supermodularity.

## Implementation notes

Values lie in an ordered cancellative additive commutative monoid, such as `ℝ`, `ℤ`, or `ℕ`;
only addition and the order are used, which is why increasing differences are stated in sum
form rather than gain form. Existence of maximizers is not assumed, as upstream: the
conclusions hold trivially when a set of maximizers is empty. Only the sufficiency half of
Milgrom and Shannon (1994, Theorem 4) is used, so completeness of preferences plays no role.

Neither implication reverses: the test file `MathEconLibTest/ComparativeStatics/Topkis.lean`
gives a quasisupermodular objective that is not supermodular and a single-crossing objective
without increasing differences, so the ordinal hypotheses are strictly weaker, as Milgrom and
Shannon observed. The `strict` clauses proved here are the strict clauses of the upstream
`Quasisupermodular` and `SingleCrossing` structures; the paper's separate *strict* single
crossing property (p. 160), which upstream does not formalize, would need strictly increasing
differences and is not claimed.

## References

Donald M. Topkis (1978), *Minimizing a Submodular Function on a Lattice*, *Operations
Research* **26**(2), 305–321. [DOI: 10.1287/opre.26.2.305](https://doi.org/10.1287/opre.26.2.305).

Paul Milgrom and Chris Shannon (1994), *Monotone Comparative Statics*, *Econometrica* **62**(1),
157–180. [DOI: 10.2307/2951479](https://doi.org/10.2307/2951479). The ordinal definitions and
the characterization used here are due to Arthur Freitas Ramos, David Barros Hulak, and Ruy
Jose Guerra Barretto de Queiroz; see `MathEconLib.ComparativeStatics.MilgromShannon`.

## Tags

monotone comparative statics, supermodularity, increasing differences, Topkis, single crossing
-/

@[expose] public section

namespace MathEconLib.ComparativeStatics

open Preferences Choice

variable {X T V : Type*} [AddCommMonoid V] [PartialOrder V] [IsOrderedCancelAddMonoid V]

/-- Supermodularity of an objective `u` on a lattice of actions (Topkis, 1978): the sum of
the values at `x` and `y` is at most the sum of the values at their meet and join. -/
def Supermodular [Lattice X] (u : X → V) : Prop :=
  ∀ x y : X, u x + u y ≤ u (x ⊓ y) + u (x ⊔ y)

/-- Increasing differences of an objective `f` in the action and the parameter (Topkis,
1978), in sum form: for actions `x ≤ y` and parameters `t ≤ t'`, the cross sum
`f x t' + f y t` is at most `f x t + f y t'`. In an ordered additive group this says the gain
`f y t - f x t` from the larger action is weakly increasing in the parameter
(`increasingDifferences_iff`). -/
def IncreasingDifferences [Preorder X] [Preorder T] (f : X → T → V) : Prop :=
  ∀ ⦃x y : X⦄ ⦃t t' : T⦄, x ≤ y → t ≤ t' → f x t' + f y t ≤ f x t + f y t'

/-- Increasing differences in gain form, when values lie in a linearly ordered additive
commutative group: the gain `f y t - f x t` from the larger action is weakly increasing in
the parameter. -/
theorem increasingDifferences_iff {W : Type*} [AddCommGroup W] [LinearOrder W]
    [IsOrderedAddMonoid W] [Preorder X] [Preorder T] {f : X → T → W} :
    IncreasingDifferences f ↔
      ∀ ⦃x y : X⦄ ⦃t t' : T⦄, x ≤ y → t ≤ t' → f y t - f x t ≤ f y t' - f x t' := by
  constructor
  · intro h x y t t' hxy ht
    have h' := add_le_add_left (h hxy ht) (-(f x t) - f x t')
    have e1 : f x t' + f y t + (-(f x t) - f x t') = f y t - f x t := by abel
    have e2 : f x t + f y t' + (-(f x t) - f x t') = f y t' - f x t' := by abel
    rwa [e1, e2] at h'
  · intro h x y t t' hxy ht
    have h' := add_le_add_left (h hxy ht) (f x t + f x t')
    have e1 : f y t - f x t + (f x t + f x t') = f x t' + f y t := by abel
    have e2 : f y t' - f x t' + (f x t + f x t') = f x t + f y t' := by abel
    rwa [e1, e2] at h'

/-- **The cardinal-to-ordinal bridge for the parameter.** Increasing differences imply the
single crossing property: if the larger action is weakly (strictly) better at `t`, the cross
sum inequality keeps it weakly (strictly) better at every `t' ≥ t`. -/
theorem IncreasingDifferences.singleCrossing [Preorder X] [Preorder T] {f : X → T → V}
    (hf : IncreasingDifferences f) :
    SingleCrossing fun t ↦ Preference.ofUtility (f · t) := by
  rw [singleCrossing_ofUtility_iff]
  refine ⟨fun {x y t t'} hxy ht h ↦ ?_, fun {x y t t'} hxy ht h ↦ ?_⟩
  · refine le_of_add_le_add_right (a := f x t) ?_
    calc f x t' + f x t = f x t + f x t' := add_comm _ _
      _ ≤ f y t + f x t' := by gcongr
      _ = f x t' + f y t := add_comm _ _
      _ ≤ f x t + f y t' := hf hxy ht
      _ = f y t' + f x t := add_comm _ _
  · refine lt_of_add_lt_add_right (a := f x t) ?_
    calc f x t' + f x t = f x t + f x t' := add_comm _ _
      _ < f y t + f x t' := by gcongr
      _ = f x t' + f y t := add_comm _ _
      _ ≤ f x t + f y t' := hf hxy ht
      _ = f y t' + f x t := add_comm _ _

section Lattice

variable [Lattice X]

/-- **The cardinal-to-ordinal bridge for the action.** A supermodular objective induces a
quasisupermodular preference: a weak (strict) gain from `x ⊓ y` to `x` forces a weak (strict)
gain from `y` to `x ⊔ y`, since supermodularity bounds the first gain below by the second. -/
theorem Supermodular.quasisupermodular {u : X → V} (hu : Supermodular u) :
    Quasisupermodular (Preference.ofUtility u) := by
  rw [quasisupermodular_ofUtility_iff]
  refine ⟨fun x y h ↦ ?_, fun x y h ↦ ?_⟩
  · refine le_of_add_le_add_left (a := u (x ⊓ y)) ?_
    calc u (x ⊓ y) + u y ≤ u x + u y := by gcongr
      _ ≤ u (x ⊓ y) + u (x ⊔ y) := hu x y
  · refine lt_of_add_lt_add_left (a := u (x ⊓ y)) ?_
    calc u (x ⊓ y) + u y < u x + u y := by gcongr
      _ ≤ u (x ⊓ y) + u (x ⊔ y) := hu x y

section Preorder

variable [Preorder T]

/-- **Topkis's conclusion via Milgrom–Shannon.** If the objective is supermodular in the
action at every parameter and has increasing differences in the action and the parameter,
then its maximizers rise in the strong set order as the parameter and the feasible set rise.
This is the sufficiency half of Milgrom and Shannon (1994, Theorem 4) applied through
`Supermodular.quasisupermodular` and `IncreasingDifferences.singleCrossing`. -/
theorem strongSetLE_ofValue_of_supermodular_of_increasingDifferences {f : X → T → V}
    (hu : ∀ t, Supermodular (f · t)) (hf : IncreasingDifferences f) {t t' : T} (ht : t ≤ t')
    {S S' : Set X} (hS : StrongSetLE S S') :
    StrongSetLE (ChoiceFunction.ofValue (f · t) S) (ChoiceFunction.ofValue (f · t') S') :=
  strongSetLE_ofValue (fun t ↦ (hu t).quasisupermodular) hf.singleCrossing ht hS

/-- Under supermodularity and increasing differences, if every feasible set `S t` has the
unique maximizer `x t` and the feasible sets rise in the strong set order with the parameter,
then `x` is monotone. For a fixed feasible sublattice `S`, take `fun _ ↦ S`. -/
theorem monotone_of_maximizers_eq_singleton_of_cardinal {f : X → T → V}
    (hu : ∀ t, Supermodular (f · t)) (hf : IncreasingDifferences f) {S : T → Set X}
    (hS : ∀ ⦃t t' : T⦄, t ≤ t' → StrongSetLE (S t) (S t')) {x : T → X}
    (hx : ∀ t, maximizers (Preference.ofUtility (f · t)) (S t) = {x t}) : Monotone x :=
  monotone_of_maximizers_eq_singleton (fun t ↦ (hu t).quasisupermodular) hf.singleCrossing hS hx

end Preorder

end Lattice

section Prod

variable [Lattice X] [Lattice T]

omit [IsOrderedCancelAddMonoid V] in
/-- Supermodularity on the product lattice `X × T` gives increasing differences in `(x; t)`:
the cross terms `(y, t)` and `(x, t')` have meet `(x, t)` and join `(y, t')` when `x ≤ y`
and `t ≤ t'`. -/
theorem Supermodular.increasingDifferences_prod {g : X × T → V} (hg : Supermodular g) :
    IncreasingDifferences fun x t ↦ g (x, t) := by
  intro x y t t' hxy ht
  have h := hg (y, t) (x, t')
  rw [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.mpr hxy, sup_eq_right.mpr ht,
    inf_eq_right.mpr hxy, inf_eq_left.mpr ht, add_comm (g (y, t)) (g (x, t'))] at h
  exact h

omit [IsOrderedCancelAddMonoid V] in
/-- Each slice of a supermodular objective on `X × T` is supermodular in the action. -/
theorem Supermodular.supermodular_prod_slice {g : X × T → V} (hg : Supermodular g) (t : T) :
    Supermodular fun x ↦ g (x, t) := by
  intro x y
  simpa only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_idem, inf_idem] using hg (x, t) (y, t)

/-- **Topkis's conclusion for a jointly supermodular objective.** If `g` is supermodular on
the product lattice `X × T`, then maximizers of `g (·, t)` rise in the strong set order as
the parameter and the feasible set rise. -/
theorem strongSetLE_ofValue_of_supermodular_prod {g : X × T → V} (hg : Supermodular g)
    {t t' : T} (ht : t ≤ t') {S S' : Set X} (hS : StrongSetLE S S') :
    StrongSetLE (ChoiceFunction.ofValue (fun x ↦ g (x, t)) S)
      (ChoiceFunction.ofValue (fun x ↦ g (x, t')) S') :=
  strongSetLE_ofValue_of_supermodular_of_increasingDifferences
    (fun t ↦ hg.supermodular_prod_slice t) hg.increasingDifferences_prod ht hS

/-- Under joint supermodularity on `X × T`, if every feasible set `S t` has the unique
maximizer `x t` and the feasible sets rise in the strong set order with the parameter, then
`x` is monotone. -/
theorem monotone_of_maximizers_eq_singleton_of_supermodular_prod {g : X × T → V}
    (hg : Supermodular g) {S : T → Set X}
    (hS : ∀ ⦃t t' : T⦄, t ≤ t' → StrongSetLE (S t) (S t')) {x : T → X}
    (hx : ∀ t, maximizers (Preference.ofUtility fun y ↦ g (y, t)) (S t) = {x t}) :
    Monotone x :=
  monotone_of_maximizers_eq_singleton_of_cardinal
    (fun t ↦ hg.supermodular_prod_slice t) hg.increasingDifferences_prod hS hx

end Prod

end MathEconLib.ComparativeStatics
