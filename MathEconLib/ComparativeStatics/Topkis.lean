/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.ComparativeStatics.MilgromShannon
public import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Tactic.Abel

/-!
# The cardinal Topkis bridge to Milgrom–Shannon

Topkis (1978) proved monotone comparative statics from cardinal hypotheses: the objective is
supermodular in the action and has increasing differences in the action and the parameter.
Milgrom and Shannon (1994) weakened those hypotheses to the ordinal quasisupermodularity and
single crossing conditions formalized in `MathEconLib.ComparativeStatics.MilgromShannon`
(Ramos, Hulak, and Queiroz). This file formalizes the bridge between the two: the cardinal
hypotheses imply the ordinal ones, so Topkis's conclusion is the sufficiency half of
Milgrom–Shannon applied to value-induced preferences. The Milgrom–Shannon characterization
itself is not reproved here.

## Main definitions

* `Supermodular u`: `u x + u y ≤ u (x ⊓ y) + u (x ⊔ y)` for all actions `x y`.
* `IncreasingDifferences f`: for actions `x ≤ y` and parameters `t ≤ t'`, the gain
  `f y t - f x t` from the larger action is weakly increasing in the parameter.

## Main statements

* `Supermodular.quasisupermodular`: a supermodular objective induces a quasisupermodular
  preference, in both the weak and the strict clause.
* `IncreasingDifferences.singleCrossing`: increasing differences imply the single crossing
  property, in both the weak and the strict clause.
* `strongSetLE_ofValue_of_supermodular_of_increasingDifferences`: Topkis's conclusion —
  maximizers rise in the strong set order as the parameter and the feasible set rise.
* `monotone_of_maximizers_eq_singleton_of_cardinal`: unique maximizers rise with the parameter.

## Implementation notes

Values lie in a linearly ordered additive commutative group, such as `ℝ`; only addition,
subtraction, and the order are used. Neither implication reverses: the test file
`MathEconLibTest/ComparativeStatics/Topkis.lean` gives a quasisupermodular objective that is
not supermodular and a single-crossing objective without increasing differences, so the
ordinal hypotheses are strictly weaker, as Milgrom and Shannon observed.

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

variable {X T V : Type*} [AddCommGroup V] [LinearOrder V] [IsOrderedAddMonoid V]

/-- Supermodularity of an objective `u` on a lattice of actions (Topkis, 1978): the sum of
the values at `x` and `y` is at most the sum of the values at their meet and join. -/
def Supermodular [Lattice X] (u : X → V) : Prop :=
  ∀ x y : X, u x + u y ≤ u (x ⊓ y) + u (x ⊔ y)

/-- Increasing differences of an objective `f` in the action and the parameter (Topkis,
1978): for actions `x ≤ y` and parameters `t ≤ t'`, the gain from the larger action,
`f y t - f x t`, is weakly increasing in the parameter. -/
def IncreasingDifferences [Preorder X] [Preorder T] (f : X → T → V) : Prop :=
  ∀ ⦃x y : X⦄ ⦃t t' : T⦄, x ≤ y → t ≤ t' → f y t - f x t ≤ f y t' - f x t'

/-- Increasing differences in sum form, without subtraction: the cross sum
`f x t' + f y t` is at most `f x t + f y t'` whenever `x ≤ y` and `t ≤ t'`. -/
theorem increasingDifferences_iff [Preorder X] [Preorder T] {f : X → T → V} :
    IncreasingDifferences f ↔
      ∀ ⦃x y : X⦄ ⦃t t' : T⦄, x ≤ y → t ≤ t' → f x t' + f y t ≤ f x t + f y t' := by
  constructor
  · intro h x y t t' hxy ht
    have h' := add_le_add_left (h hxy ht) (f x t + f x t')
    have e1 : f y t - f x t + (f x t + f x t') = f x t' + f y t := by abel
    have e2 : f y t' - f x t' + (f x t + f x t') = f x t + f y t' := by abel
    rwa [e1, e2] at h'
  · intro h x y t t' hxy ht
    have h' := add_le_add_left (h hxy ht) (-(f x t) - f x t')
    have e1 : f x t' + f y t + (-(f x t) - f x t') = f y t - f x t := by abel
    have e2 : f x t + f y t' + (-(f x t) - f x t') = f y t' - f x t' := by abel
    rwa [e1, e2] at h'

section Lattice

variable [Lattice X]

/-- **The cardinal-to-ordinal bridge for the action.** A supermodular objective induces a
quasisupermodular preference: a weak (strict) gain from `x ⊓ y` to `x` forces a weak (strict)
gain from `y` to `x ⊔ y`, since supermodularity bounds the first gain below by the second. -/
theorem Supermodular.quasisupermodular {u : X → V} (hu : Supermodular u) :
    Quasisupermodular (Preference.ofUtility u) := by
  rw [quasisupermodular_ofUtility_iff]
  refine ⟨fun x y h ↦ ?_, fun x y h ↦ ?_⟩
  · exact le_of_add_le_add_left ((add_le_add_left h (u y)).trans (hu x y))
  · exact lt_of_add_lt_add_left ((add_lt_add_left h (u y)).trans_le (hu x y))

section Preorder

variable [Preorder T]

/-- **The cardinal-to-ordinal bridge for the parameter.** Increasing differences imply the
single crossing property: if the larger action is weakly (strictly) better at `t`, its gain
is nonnegative (positive) at `t`, hence also at every `t' ≥ t`. -/
theorem IncreasingDifferences.singleCrossing {f : X → T → V} (hf : IncreasingDifferences f) :
    SingleCrossing fun t ↦ Preference.ofUtility (f · t) := by
  rw [singleCrossing_ofUtility_iff]
  refine ⟨fun {x y t t'} hxy ht h ↦ ?_, fun {x y t t'} hxy ht h ↦ ?_⟩
  · exact sub_nonneg.mp ((sub_nonneg.mpr h).trans (hf hxy ht))
  · exact sub_pos.mp ((sub_pos.mpr h).trans_le (hf hxy ht))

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

end MathEconLib.ComparativeStatics
