/-
Copyright (c) 2026 Arthur Freitas Ramos, David Barros Hulak,
Ruy Jose Guerra Barretto de Queiroz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy Jose Guerra Barretto de Queiroz
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.Quiver.ConnectedComponent
public import Mathlib.Combinatorics.Quiver.Path.Weight
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.Linarith

/-!
# Potentials from paths without negative cycles

Let `w` weight the arrows of a quiver `V` by real numbers. A potential for `w` is a function
`φ : V → ℝ` with `φ t - φ s ≤ w e` for every arrow `e : s ⟶ t`. Summing these inequalities along
a path shows that a potential rules out closed paths of negative weight.

Conversely, suppose that no closed path has negative weight and fix an anchor `a`. The infimum
of the weights of the paths from `a` to `t` satisfies the constraint of an arrow `s ⟶ t` once
some path leads from `a` to `s` and some path returns from `t` to `a`. The return path closes
every path from `a` to `t`, so its weight bounds all of their weights from below. On a strongly
connected quiver, any vertex can serve as the anchor. No finiteness or countability of `V` is
assumed.

In the complete quiver on a type, with one arrow from each vertex to each vertex, the direct
arrows supply both paths. Rochet's cyclic monotonicity theorem in mechanism design is this case.

## Main definitions

* `Quiver.HasNoNegativeCycle w`: every closed path has nonnegative weight.
* `Quiver.pathPotential w a t`: the infimum of the weights of the paths from `a` to `t`.
* `Quiver.Complete α`: the complete quiver on `α`, loops included.
* `Quiver.Complete.weight w`: the arrow weights of the complete quiver given by a function `w` of
  the endpoints.
* `Quiver.Complete.path a l b`: the path of the complete quiver from `a` through the vertices of
  `l` to `b`.

## Main statements

* `Quiver.HasNoNegativeCycle.pathPotential_sub_le`: the path potential satisfies the constraint
  of an arrow whose source is reachable from the anchor and whose target can return to it.
* `Quiver.HasNoNegativeCycle.neg_le_pathPotential`, `Quiver.HasNoNegativeCycle.pathPotential_le`:
  a return path bounds the path potential below, and a path from the anchor bounds it above.
* `Quiver.le_pathPotential`: every potential, normalized at the anchor, lies below the path
  potential.
* `Quiver.hasNoNegativeCycle_iff_exists_potential`: a strongly connected quiver admits a potential
  exactly when no closed path has negative weight.

## Implementation notes

Path weights are Mathlib's `Quiver.Path.addWeight`. The material is ported from the standalone
Rochet formalization at https://github.com/Arthur742Ramos/rochet-cyclic-monotonicity-lean
(commit `88171ba`), which represents walks in the complete graph as lists.

## Tags

shortest path, potential, negative cycle, difference constraints
-/

@[expose] public section

namespace Quiver

variable {V : Type*} [Quiver V]

/-- Every closed path has nonnegative weight under `w`. -/
def HasNoNegativeCycle (w : ∀ {i j : V}, (i ⟶ j) → ℝ) : Prop :=
  ∀ ⦃a : V⦄ (p : Path a a), 0 ≤ p.addWeight w

/-- The infimum of the weights under `w` of the paths from `a` to `t`. It is the greatest lower
bound of these weights when some path leads from `a` to `t` and, absent negative cycles, some path
returns from `t` to `a`. -/
noncomputable def pathPotential (w : ∀ {i j : V}, (i ⟶ j) → ℝ) (a t : V) : ℝ :=
  ⨅ p : Path a t, p.addWeight w

variable {w : ∀ {i j : V}, (i ⟶ j) → ℝ}

/-- A potential bounds the weight of every path below by its change along the path. -/
theorem Path.sub_le_addWeight {φ : V → ℝ} (hφ : ∀ {s t : V} (e : s ⟶ t), φ t - φ s ≤ w e)
    {a t : V} (p : Path a t) : φ t - φ a ≤ p.addWeight w := by
  induction p with
  | nil => simp
  | cons p e ih =>
    rw [Path.addWeight_cons]
    linarith [hφ e]

/-- A function satisfying the constraint of every arrow rules out closed paths of negative
weight. -/
theorem hasNoNegativeCycle_of_potential {φ : V → ℝ}
    (hφ : ∀ {s t : V} (e : s ⟶ t), φ t - φ s ≤ w e) : HasNoNegativeCycle w := by
  intro a p
  simpa using p.sub_le_addWeight hφ

namespace HasNoNegativeCycle

variable (h : HasNoNegativeCycle w)
include h

/-- A path back to the anchor bounds below the weight of every path from it. -/
theorem neg_addWeight_le {a t : V} (q : Path t a) (p : Path a t) :
    -q.addWeight w ≤ p.addWeight w := by
  have := h (p.comp q)
  rw [Path.addWeight_comp] at this
  linarith

private theorem bddBelow_addWeight {a t : V} (q : Path t a) :
    BddBelow (Set.range fun p : Path a t ↦ p.addWeight w) :=
  ⟨-q.addWeight w, by rintro _ ⟨p, rfl⟩; exact h.neg_addWeight_le q p⟩

/-- The path potential vanishes at its anchor. -/
theorem pathPotential_self (a : V) : pathPotential w a a = 0 := by
  have : Nonempty (Path a a) := ⟨.nil⟩
  refine le_antisymm ?_ (le_ciInf fun p ↦ h p)
  exact (ciInf_le (h.bddBelow_addWeight .nil) .nil).trans_eq (Path.addWeight_nil _ _)

/-- A path from the anchor bounds the path potential above, given a path back to the anchor. -/
theorem pathPotential_le {a t : V} (q : Path t a) (p : Path a t) :
    pathPotential w a t ≤ p.addWeight w :=
  ciInf_le (h.bddBelow_addWeight q) p

/-- A path back to the anchor bounds the path potential below. -/
theorem neg_le_pathPotential {a t : V} [Nonempty (Path a t)] (q : Path t a) :
    -q.addWeight w ≤ pathPotential w a t :=
  le_ciInf (h.neg_addWeight_le q)

/-- The path potential satisfies the constraint of an arrow `e : s ⟶ t` when some path leads from
the anchor to `s` and some path returns from `t` to the anchor. -/
theorem pathPotential_sub_le {a s t : V} [Nonempty (Path a s)] (q : Path t a) (e : s ⟶ t) :
    pathPotential w a t - pathPotential w a s ≤ w e := by
  have : pathPotential w a t - w e ≤ pathPotential w a s := le_ciInf fun p ↦ by
    have := h.pathPotential_le q (p.cons e)
    rw [Path.addWeight_cons] at this
    linarith
  linarith

end HasNoNegativeCycle

/-- Every potential, normalized at the anchor, lies below the path potential. -/
theorem le_pathPotential {φ : V → ℝ} (hφ : ∀ {s t : V} (e : s ⟶ t), φ t - φ s ≤ w e)
    {a t : V} [Nonempty (Path a t)] : φ t - φ a ≤ pathPotential w a t :=
  le_ciInf fun p ↦ p.sub_le_addWeight hφ

/-- A strongly connected quiver admits a potential exactly when no closed path has negative
weight. -/
theorem hasNoNegativeCycle_iff_exists_potential (hV : IsStronglyConnected V) :
    HasNoNegativeCycle w ↔ ∃ φ : V → ℝ, ∀ {s t : V} (e : s ⟶ t), φ t - φ s ≤ w e := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hφ⟩ ↦ hasNoNegativeCycle_of_potential hφ⟩
  rcases isEmpty_or_nonempty V with hV₀ | ⟨⟨a⟩⟩
  · exact ⟨isEmptyElim, fun {s} _ _ ↦ (IsEmpty.false s).elim⟩
  · refine ⟨pathPotential w a, fun {s t} e ↦ ?_⟩
    have := hV a s
    exact h.pathPotential_sub_le (hV t a).some e

/-- The complete quiver on `α`: one arrow from each vertex to each vertex, loops included. Its
vertices wrap the elements of `α`, so that a quiver structure on `α` itself is unaffected. It is
canonically isomorphic to the underlying quiver of `CategoryTheory.Codiscrete α`. -/
structure Complete (α : Type*) where
  /-- The element of `α` at a vertex of the complete quiver. -/
  as : α

instance (α : Type*) : Quiver (Complete α) := ⟨fun _ _ ↦ Unit⟩

namespace Complete

variable {α : Type*}

/-- The arrow weights of the complete quiver given by a function `w` of the endpoints. -/
def weight {R : Type*} (w : α → α → R) {s t : Complete α} (_ : s ⟶ t) : R := w s.as t.as

@[simp] theorem weight_apply {R : Type*} (w : α → α → R) {s t : Complete α} (e : s ⟶ t) :
    weight w e = w s.as t.as := rfl

/-- The path of the complete quiver that starts at `a`, visits the vertices of `l` in order and
ends at `b`, with one arrow for each step. -/
def path : (a : α) → List α → (b : α) → Path (mk a) (mk b)
  | a, [], b => Hom.toPath (V := Complete α) (a := mk a) (b := mk b) ()
  | a, t :: l, b => (Hom.toPath (V := Complete α) (a := mk a) (b := mk t) ()).comp (path t l b)

@[simp] theorem addWeightOfEPs_path_nil {R : Type*} [AddMonoid R] (w : α → α → R) (a b : α) :
    (path a [] b).addWeightOfEPs (fun s t ↦ w s.as t.as) = w a b := by
  simp [path, Hom.toPath, Path.addWeightOfEPs_cons, Path.addWeightOfEPs_nil]

@[simp] theorem addWeightOfEPs_path_cons {R : Type*} [AddMonoid R] (w : α → α → R) (a t : α)
    (l : List α) (b : α) :
    (path a (t :: l) b).addWeightOfEPs (fun s t ↦ w s.as t.as) =
      w a t + (path t l b).addWeightOfEPs (fun s t ↦ w s.as t.as) := by
  simp [path, Hom.toPath, Path.addWeightOfEPs_comp, Path.addWeightOfEPs_cons,
    Path.addWeightOfEPs_nil]

@[simp] theorem addWeight_path_nil {R : Type*} [AddMonoid R] (w : α → α → R) (a b : α) :
    (path a [] b).addWeight (weight w) = w a b :=
  addWeightOfEPs_path_nil w a b

@[simp] theorem addWeight_path_cons {R : Type*} [AddMonoid R] (w : α → α → R) (a t : α)
    (l : List α) (b : α) :
    (path a (t :: l) b).addWeight (weight w) = w a t + (path t l b).addWeight (weight w) :=
  addWeightOfEPs_path_cons w a t l b

/-- The direct arrow is a path between any two vertices of the complete quiver. -/
instance (a b : Complete α) : Nonempty (Path a b) := ⟨path a.as [] b.as⟩

/-- The complete quiver is strongly connected. -/
theorem isStronglyConnected : IsStronglyConnected (Complete α) := fun _ _ ↦ inferInstance

end Complete

end Quiver

end
