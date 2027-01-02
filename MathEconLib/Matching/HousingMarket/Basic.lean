/-
Copyright (c) 2026 Arthur Freitas Ramos, David Barros Hulak,
  Ruy Jose Guerra Barretto de Queiroz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy Jose Guerra Barretto de Queiroz
-/
module

public import MathEconLib.Preferences.Complete
public import MathEconLib.Welfare.Pareto
public import Mathlib.Data.Set.Function
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Defs.LinearOrder

/-!
# Housing markets, the core, and the strict core

In the housing market of Shapley and Scarf (1974), every agent owns one indivisible house, wants
exactly one house, and ranks all houses strictly. There is no money. A coalition can trade only the
houses its own members are endowed with.

## Scope and conventions

* The endowment `mkt.endow : I ≃ H` matches agents with houses one to one. An allocation is also a
  bijection `x : I ≃ H`, so every house is assigned and no two agents share one.
* Each agent has a linear order on houses. Larger houses are preferred, and `mkt.lt i a b` says
  that agent `i` strictly prefers `b` to `a`. Ties between distinct houses are out of scope.
* A coalition is a set `S : Set I`. A reassignment for `S` is a function `y : I → H` that maps `S`
  bijectively onto the houses `mkt.endow '' S`. Its values outside `S` are irrelevant.
* The definitions allow any number of agents. The existence results in
  `MathEconLib.Matching.HousingMarket.TopTradingCycles` need finitely many.

## Main definitions

* `HousingMarket I H`: an endowment and a strict ranking of houses for each agent.
* `HousingMarket.IsReassignment`: a coalition reallocates exactly its own endowed houses.
* `HousingMarket.IsInCore`: no nonempty coalition has a reassignment that makes every member
  strictly better off.
* `HousingMarket.IsInStrictCore`: no nonempty coalition has a reassignment that makes every member
  weakly better off and some member strictly better off.
* `HousingMarket.IndividuallyRational`: every agent weakly prefers the assigned house to the
  endowed one.
* `HousingMarket.IsParetoEfficient`: `Welfare.IsParetoEfficient` among all allocations, when each
  agent ranks allocations by the house received.

## Main statements

* `HousingMarket.IsInStrictCore.isInCore`: the strict core is contained in the core.
* `HousingMarket.IsInStrictCore.isParetoEfficient`: strict-core allocations are Pareto efficient.
* `HousingMarket.IsInCore.individuallyRational`: core allocations are individually rational.

The inclusion of the strict core in the core can be proper. A three-agent example is in
`MathEconLibExamples/Matching/HousingMarket.lean`.

## References

* Lloyd Shapley and Herbert Scarf (1974), *On cores and indivisibility*, *Journal of Mathematical
  Economics* **1**(1), 23–37.
  [DOI: 10.1016/0304-4068(74)90033-0](https://doi.org/10.1016/0304-4068%2874%2990033-0).
* Alvin E. Roth and Andrew Postlewaite (1977), *Weak versus strong domination in a market with
  indivisible goods*, *Journal of Mathematical Economics* **4**(2), 131–137.
  [DOI: 10.1016/0304-4068(77)90004-0](https://doi.org/10.1016/0304-4068%2877%2990004-0).

## Provenance

The definitions are adapted from
[top-trading-cycles-lean](https://github.com/Arthur742Ramos/top-trading-cycles-lean/tree/9fc2a2130983b494831f95b831b9cf28620cf556)
by the same authors, under the BSD 3-Clause License reproduced in
`MathEconLib/Matching/HousingMarket/LICENSE.top-trading-cycles-lean`. The source has `n` agents and
houses indexed by `Fin n`, rankings in which a smaller rank is better, and functions as
allocations.

## Tags

housing market, indivisible goods, core, strict core, weak domination
-/

@[expose] public section

namespace MathEconLib.Matching

open Preferences

universe u v

/-- A housing market: each agent in `I` owns one house in `H`, and ranks all houses strictly.
Larger houses are preferred. -/
structure HousingMarket (I : Type u) (H : Type v) where
  /-- The house each agent owns. Every house has exactly one owner. -/
  endow : I ≃ H
  /-- Agent `i`'s strict ranking of houses; larger houses are preferred. -/
  pref : I → LinearOrder H

namespace HousingMarket

variable {I : Type u} {H : Type v} (mkt : HousingMarket I H)

/-! ## Preference relations as data -/

/-- Strict preference of agent `i`: `i` prefers `b` to `a`. -/
def lt (i : I) (a b : H) : Prop :=
  letI := mkt.pref i
  a < b

/-- Weak preference of agent `i`: `i` prefers `b` to `a`, or they are the same house. -/
def le (i : I) (a b : H) : Prop :=
  letI := mkt.pref i
  a ≤ b

/-- An agent weakly prefers `b` to `a` exactly when the agent does not strictly prefer `a`. -/
theorem not_lt_iff_le {i : I} {a b : H} : ¬mkt.lt i b a ↔ mkt.le i a b := by
  let := mkt.pref i
  exact not_lt

/-- Strict preference implies weak preference. -/
theorem lt.le {mkt : HousingMarket I H} {i : I} {a b : H} (h : mkt.lt i a b) : mkt.le i a b := by
  let := mkt.pref i
  exact le_of_lt h

/-! ## The core and the strict core -/

/-- The coalition `S` can bring about `y` with its own houses: `y` maps `S` bijectively onto the
houses that members of `S` are endowed with. Values of `y` outside `S` are irrelevant. -/
def IsReassignment (S : Set I) (y : I → H) : Prop :=
  Set.BijOn y S (mkt.endow '' S)

/-- `x` is in the core: no nonempty coalition can reassign its own endowed houses so that every
member strictly prefers the new house to the one received under `x`. -/
def IsInCore (x : I ≃ H) : Prop :=
  ∀ S : Set I, S.Nonempty → ∀ y : I → H, mkt.IsReassignment S y →
    ¬∀ i ∈ S, mkt.lt i (x i) (y i)

/-- `x` is in the strict core: no nonempty coalition can reassign its own endowed houses so that
every member weakly prefers the new house to the one received under `x` and some member strictly
prefers it. -/
def IsInStrictCore (x : I ≃ H) : Prop :=
  ∀ S : Set I, S.Nonempty → ∀ y : I → H, mkt.IsReassignment S y →
    ¬((∀ i ∈ S, mkt.le i (x i) (y i)) ∧ ∃ i ∈ S, mkt.lt i (x i) (y i))

/-! ## Individual rationality and Pareto efficiency -/

/-- Individual rationality: every agent weakly prefers the house received under `x` to the
endowed house. -/
def IndividuallyRational (x : I ≃ H) : Prop :=
  ∀ i, mkt.le i (mkt.endow i) (x i)

/-- Agent `i`'s ranking of allocations by the house `i` receives. The agent is indifferent between
allocations that assign `i` the same house. -/
def allocationPreference (i : I) : CompletePreference (I ≃ H) :=
  (CompletePreference.ofLinearOrder (mkt.pref i)).comap (fun x ↦ x i)

@[simp]
theorem allocationPreference_le (i : I) (x y : I ≃ H) :
    (mkt.allocationPreference i).le x y ↔ mkt.le i (x i) (y i) := Iff.rfl

@[simp]
theorem allocationPreference_lt (i : I) (x y : I ≃ H) :
    (mkt.allocationPreference i).lt x y ↔ mkt.lt i (x i) (y i) := by
  let := mkt.pref i
  exact lt_iff_le_not_ge.symm

/-- Pareto efficiency among all allocations, when each agent ranks allocations by the house
received. -/
def IsParetoEfficient (x : I ≃ H) : Prop :=
  Welfare.IsParetoEfficient (fun i ↦ (mkt.allocationPreference i).toPreference) Set.univ x

/-- `x` is Pareto efficient exactly when no allocation makes every agent weakly better off and some
agent strictly better off. -/
theorem isParetoEfficient_iff (x : I ≃ H) :
    mkt.IsParetoEfficient x ↔
      ∀ y : I ≃ H, ¬((∀ i, mkt.le i (x i) (y i)) ∧ ∃ i, mkt.lt i (x i) (y i)) := by
  simp [IsParetoEfficient, Welfare.isParetoEfficient_iff, Welfare.ParetoImprovement]

/-! ## Relations between the solution concepts -/

variable {mkt} {x : I ≃ H}

/-- The strict core is contained in the core. -/
theorem IsInStrictCore.isInCore (hx : mkt.IsInStrictCore x) : mkt.IsInCore x :=
  fun S hS y hy hlt ↦
    hx S hS y hy ⟨fun i hi ↦ (hlt i hi).le, hS.imp fun i hi ↦ ⟨hi, hlt i hi⟩⟩

/-- Core allocations are individually rational: an agent who strictly preferred the endowed house
would gain by keeping it. -/
theorem IsInCore.individuallyRational (hx : mkt.IsInCore x) : mkt.IndividuallyRational x := by
  intro i
  rw [← mkt.not_lt_iff_le]
  intro hlt
  refine hx {i} (Set.singleton_nonempty i) mkt.endow mkt.endow.injective.injOn.bijOn_image ?_
  rintro _ rfl
  exact hlt

/-- Strict-core allocations are individually rational. -/
theorem IsInStrictCore.individuallyRational (hx : mkt.IsInStrictCore x) :
    mkt.IndividuallyRational x :=
  hx.isInCore.individuallyRational

/-- Strict-core allocations are Pareto efficient: a Pareto improvement would be a reassignment for
the coalition of all agents. -/
theorem IsInStrictCore.isParetoEfficient (hx : mkt.IsInStrictCore x) :
    mkt.IsParetoEfficient x := by
  rw [isParetoEfficient_iff]
  rintro y ⟨hle, i, hi⟩
  refine hx Set.univ ⟨i, trivial⟩ y ?_ ⟨fun j _ ↦ hle j, i, trivial, hi⟩
  rw [IsReassignment, Set.image_univ, mkt.endow.surjective.range_eq]
  exact y.bijective.bijOn_univ

end HousingMarket

end MathEconLib.Matching
