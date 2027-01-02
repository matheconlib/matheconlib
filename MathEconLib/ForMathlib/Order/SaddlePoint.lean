/-
Copyright (c) 2026 Arthur Freitas Ramos, David Barros Hulak,
  Ruy Jose Guerra Barretto de Queiroz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy Jose Guerra Barretto de Queiroz
-/
module

public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Order.SaddlePoint

/-!
# Uniqueness and extremal characterizations of saddle values

Mathlib's `isSaddlePointOn_value` computes both iterated extrema of a map at a saddle point when
the codomain is a complete linear order. This file gives the analogue for global saddle points of
maps into a conditionally complete lattice, such as `ℝ`, where the iterated suprema and infima need
boundedness hypotheses. Only the inner extrema need bounds: the saddle point bounds the outer ones.

## Main statements

* `IsSaddlePointOn.value_eq`: Two feasible saddle points have equal values in any partial order.
* `IsSaddlePointOn.ciInf_ciSup_eq`: At a global saddle point `(a, b)` of `f`, if each `f x` is
  bounded above, then `⨅ x, ⨆ y, f x y = f a b`.
* `IsSaddlePointOn.ciSup_ciInf_eq`: At a global saddle point `(a, b)` of `f`, if each `(f · y)` is
  bounded below, then `⨆ y, ⨅ x, f x y = f a b`.
-/

@[expose] public section

section

variable {E F β : Type*} {X : Set E} {Y : Set F} {f : E → F → β}

/-- Two saddle points of `f` on `X × Y` whose actions lie in `X` and `Y` give `f` the same value:
`f a b ≤ f a' b ≤ f a' b'` through the cross pair `(a', b)`, and `f a' b' ≤ f a b' ≤ f a b`
through `(a, b')`. -/
theorem IsSaddlePointOn.value_eq [PartialOrder β] {a a' : E} {b b' : F} (ha : a ∈ X)
    (ha' : a' ∈ X) (hb : b ∈ Y) (hb' : b' ∈ Y) (h : IsSaddlePointOn X Y f a b)
    (h' : IsSaddlePointOn X Y f a' b') : f a b = f a' b' :=
  le_antisymm ((h a' ha' b hb).trans (h' a' ha' b hb)) ((h' a ha b' hb').trans (h a ha b' hb'))

end

open Set

variable {E F β : Type*} [ConditionallyCompleteLattice β] {f : E → F → β} {a : E} {b : F}

/-- At a global saddle point `(a, b)` of `f`, with `a` minimizing and `b` maximizing, the infimum
over `x` of the supremum over `y` of `f x y` is `f a b`, provided each `f x` is bounded above. -/
theorem IsSaddlePointOn.ciInf_ciSup_eq (h : IsSaddlePointOn univ univ f a b)
    (hf : ∀ x, BddAbove (range (f x))) :
    ⨅ x, ⨆ y, f x y = f a b := by
  have : Nonempty E := ⟨a⟩
  have : Nonempty F := ⟨b⟩
  have hle (x : E) : f a b ≤ ⨆ y, f x y :=
    (h x trivial b trivial).trans (le_ciSup (hf x) b)
  refine le_antisymm ?_ (le_ciInf hle)
  exact (ciInf_le ⟨f a b, forall_mem_range.2 hle⟩ a).trans
    (ciSup_le fun y ↦ h a trivial y trivial)

/-- At a global saddle point `(a, b)` of `f`, with `a` minimizing and `b` maximizing, the supremum
over `y` of the infimum over `x` of `f x y` is `f a b`, provided each `(f · y)` is bounded below. -/
theorem IsSaddlePointOn.ciSup_ciInf_eq (h : IsSaddlePointOn univ univ f a b)
    (hf : ∀ y, BddBelow (range (f · y))) :
    ⨆ y, ⨅ x, f x y = f a b := by
  have : Nonempty E := ⟨a⟩
  have : Nonempty F := ⟨b⟩
  have hle (y : F) : ⨅ x, f x y ≤ f a b :=
    (ciInf_le (hf y) a).trans (h a trivial y trivial)
  refine le_antisymm (ciSup_le hle) ?_
  exact (le_ciInf fun x ↦ h x trivial b trivial).trans
    (le_ciSup ⟨f a b, forall_mem_range.2 hle⟩ b)
