/-
Copyright (c) 2026 Arthur Freitas Ramos, David Barros Hulak,
  Ruy Jose Guerra Barretto de Queiroz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy Jose Guerra Barretto de Queiroz
-/
module

public import Mathlib.Order.SaddlePoint

/-!
# Saddle points share one value

Mathlib's `IsSaddlePointOn X Y f a b` says that `f a y ≤ f x b` for every `x ∈ X` and `y ∈ Y`:
the first argument minimizes and the second maximizes. When two saddle points lie in the feasible
sets, `f` takes the same value at both. Each value is bounded by `f` at a cross pair, one action
from each saddle point, so a partial order on the values suffices; no lattice structure, topology
or minimax theorem is needed. Mathlib's `IsSaddlePointOn.swap_left` and
`IsSaddlePointOn.swap_right` show that the cross pairs are saddle points too.

## Main statements

* `IsSaddlePointOn.value_eq`: Two saddle points of `f` whose actions lie in the feasible sets give
  `f` the same value.

## Tags

saddle point, minimax, value
-/

@[expose] public section

variable {E F β : Type*} {X : Set E} {Y : Set F} {f : E → F → β}

/-- Two saddle points of `f` on `X × Y` whose actions lie in `X` and `Y` give `f` the same value:
`f a b ≤ f a' b ≤ f a' b'` through the cross pair `(a', b)`, and `f a' b' ≤ f a b' ≤ f a b`
through `(a, b')`. -/
theorem IsSaddlePointOn.value_eq [PartialOrder β] {a a' : E} {b b' : F} (ha : a ∈ X)
    (ha' : a' ∈ X) (hb : b ∈ Y) (hb' : b' ∈ Y) (h : IsSaddlePointOn X Y f a b)
    (h' : IsSaddlePointOn X Y f a' b') : f a b = f a' b' :=
  le_antisymm ((h a' ha' b hb).trans (h' a' ha' b hb)) ((h' a ha b' hb').trans (h a ha b' hb'))
