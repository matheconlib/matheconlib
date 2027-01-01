/-
Copyright (c) 2026 Arthur Freitas Ramos, David Barros Hulak,
Ruy Jose Guerra Barretto de Queiroz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy Jose Guerra Barretto de Queiroz,
  Tetsuya Kaji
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
vertices wrap the elements of `α`, so that a quiver structure on `α` itself is unaffected. -/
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

@[simp] theorem addWeight_path_nil {R : Type*} [AddMonoid R] (w : α → α → R) (a b : α) :
    (path a [] b).addWeight (weight w) = w a b := by
  simp [path, Hom.toPath]

@[simp] theorem addWeight_path_cons {R : Type*} [AddMonoid R] (w : α → α → R) (a t : α)
    (l : List α) (b : α) :
    (path a (t :: l) b).addWeight (weight w) = w a t + (path t l b).addWeight (weight w) := by
  simp [path, Hom.toPath]

/-- The direct arrow is a path between any two vertices of the complete quiver. -/
instance (a b : Complete α) : Nonempty (Path a b) := ⟨path a.as [] b.as⟩

/-- The complete quiver is strongly connected. -/
theorem isStronglyConnected : IsStronglyConnected (Complete α) := fun _ _ ↦ inferInstance

end Complete

/-! ## Potentials with prescribed bounds

The following envelope results were contributed by Tetsuya Kaji in the review of
MathEconLib PR #2127, motivated by the payment extension problem in #1964.
-/

section Bounds

variable {ι κ : Type*} {x : ι → V} {u : ι → ℝ} {y : κ → V} {l : κ → ℝ}

/-- The infimum over `i` of the bound `u i` at `x i` plus the weight of a path from `x i` to `t`.
As a real infimum, it is `0` by convention when there is no such path or the values are not bounded
below. -/
noncomputable def upperPotential (w : ∀ {i j : V}, (i ⟶ j) → ℝ) (x : ι → V) (u : ι → ℝ)
    (t : V) : ℝ :=
  ⨅ q : Σ i, Path (x i) t, u q.1 + q.2.addWeight w

/-- The supremum over `j` of the bound `l j` at `y j` minus the weight of a path from `t` to
`y j`. As a real supremum, it is `0` by convention when there is no such path or the values are not
bounded above. -/
noncomputable def lowerPotential (w : ∀ {i j : V}, (i ⟶ j) → ℝ) (y : κ → V) (l : κ → ℝ)
    (t : V) : ℝ :=
  ⨆ q : Σ j, Path t (y j), l q.1 - q.2.addWeight w

/-- If at every vertex the values carried by paths from the upper bounds are nonempty and bounded
below, their infimum is the greatest potential within these bounds. No lower bounds are needed. -/
theorem isGreatest_upperPotential (hx : ∀ t, ∃ i, Nonempty (Path (x i) t))
    (hb : ∀ t, BddBelow (Set.range fun q : Σ i, Path (x i) t ↦ u q.1 + q.2.addWeight w)) :
    IsGreatest {φ : V → ℝ | (∀ {s t : V} (e : s ⟶ t), φ t - φ s ≤ w e) ∧ ∀ i, φ (x i) ≤ u i}
      (upperPotential w x u) := by
  have hne (t : V) : Nonempty (Σ i, Path (x i) t) := let ⟨i, ⟨p⟩⟩ := hx t; ⟨⟨i, p⟩⟩
  refine ⟨⟨fun {s t} e ↦ ?_, fun i ↦ ?_⟩, fun φ hφ t ↦ le_ciInf fun q ↦ ?_⟩
  · rw [sub_le_comm]
    refine le_ciInf fun q ↦ ?_
    have := ciInf_le (hb t) ⟨q.1, q.2.cons e⟩
    rw [Path.addWeight_cons] at this
    exact sub_le_iff_le_add.2 (this.trans_eq (add_assoc _ _ _).symm)
  · simpa [upperPotential] using ciInf_le (hb (x i)) ⟨i, .nil⟩
  · linarith [q.2.sub_le_addWeight hφ.1, hφ.2 q.1]

/-- If at every vertex the values carried by paths to the lower bounds are nonempty and bounded
above, their supremum is the least potential within these bounds. No upper bounds are needed. -/
theorem isLeast_lowerPotential (hy : ∀ t, ∃ j, Nonempty (Path t (y j)))
    (hb : ∀ t, BddAbove (Set.range fun q : Σ j, Path t (y j) ↦ l q.1 - q.2.addWeight w)) :
    IsLeast {φ : V → ℝ | (∀ {s t : V} (e : s ⟶ t), φ t - φ s ≤ w e) ∧ ∀ j, l j ≤ φ (y j)}
      (lowerPotential w y l) := by
  have hne (t : V) : Nonempty (Σ j, Path t (y j)) := let ⟨j, ⟨p⟩⟩ := hy t; ⟨⟨j, p⟩⟩
  refine ⟨⟨fun {s t} e ↦ ?_, fun j ↦ ?_⟩, fun φ hφ t ↦ ciSup_le fun q ↦ ?_⟩
  · rw [sub_le_iff_le_add]
    refine ciSup_le fun q ↦ ?_
    have hs : l q.1 - (e.toPath.comp q.2).addWeight w ≤ lowerPotential w y l s :=
      le_ciSup (hb s) ⟨q.1, e.toPath.comp q.2⟩
    have he : e.toPath.addWeight w = w e := by simp [Hom.toPath]
    rw [Path.addWeight_comp, he] at hs
    linarith
  · simpa [lowerPotential] using le_ciSup (hb (y j)) ⟨j, .nil⟩
  · linarith [q.2.sub_le_addWeight hφ.1, hφ.2 q.1]

/-- Suppose that every vertex can be reached from a vertex with an upper bound and can reach a
vertex with a lower bound. A potential within the bounds exists exactly when no path from an
upper bound to a lower bound weighs less than the increase it has to allow. Under this
condition on paths, the reachability assumptions make both envelopes finite. They are not necessary
for a potential to exist. -/
theorem exists_potential_bounds_iff (hx : ∀ t, ∃ i, Nonempty (Path (x i) t))
    (hy : ∀ t, ∃ j, Nonempty (Path t (y j))) :
    (∃ φ : V → ℝ, (∀ {s t : V} (e : s ⟶ t), φ t - φ s ≤ w e) ∧
        (∀ i, φ (x i) ≤ u i) ∧ ∀ j, l j ≤ φ (y j)) ↔
      ∀ i j (p : Path (x i) (y j)), l j - u i ≤ p.addWeight w := by
  constructor
  · rintro ⟨φ, hφ, hu, hl⟩ i j p
    linarith [p.sub_le_addWeight hφ, hu i, hl j]
  · intro h
    have hb (t : V) :
        BddBelow (Set.range fun q : Σ i, Path (x i) t ↦ u q.1 + q.2.addWeight w) := by
      obtain ⟨j, ⟨r⟩⟩ := hy t
      refine ⟨l j - r.addWeight w, Set.forall_mem_range.2 fun q ↦ ?_⟩
      have := h q.1 j (q.2.comp r)
      rw [Path.addWeight_comp] at this
      linarith
    obtain ⟨⟨hφ, hu⟩, -⟩ := isGreatest_upperPotential hx hb
    refine ⟨_, hφ, hu, fun j ↦ ?_⟩
    obtain ⟨i, ⟨p⟩⟩ := hx (y j)
    have : Nonempty (Σ i, Path (x i) (y j)) := ⟨⟨i, p⟩⟩
    exact le_ciInf fun q ↦ by linarith [h q.1 j q.2]

/-- If some potential satisfies the bounds, the values at `t` of all such potentials form the
closed interval between `lowerPotential w y l t` and `upperPotential w x u t`. -/
theorem image_potential_bounds (hx : ∀ t, ∃ i, Nonempty (Path (x i) t))
    (hy : ∀ t, ∃ j, Nonempty (Path t (y j)))
    (h : ∀ i j (p : Path (x i) (y j)), l j - u i ≤ p.addWeight w) (t : V) :
    (fun φ : V → ℝ ↦ φ t) '' {φ | (∀ {s t : V} (e : s ⟶ t), φ t - φ s ≤ w e) ∧
        (∀ i, φ (x i) ≤ u i) ∧ ∀ j, l j ≤ φ (y j)} =
      Set.Icc (lowerPotential w y l t) (upperPotential w x u t) := by
  obtain ⟨ψ, hψ, hψu, hψl⟩ := (exists_potential_bounds_iff hx hy).2 h
  obtain ⟨⟨hU, hUu⟩, hU'⟩ := isGreatest_upperPotential (w := w) (u := u) hx fun t ↦
    ⟨ψ t, Set.forall_mem_range.2 fun q ↦ by linarith [q.2.sub_le_addWeight hψ, hψu q.1]⟩
  obtain ⟨⟨hL, hLl⟩, hL'⟩ := isLeast_lowerPotential (w := w) (l := l) hy fun t ↦
    ⟨ψ t, Set.forall_mem_range.2 fun q ↦ by linarith [q.2.sub_le_addWeight hψ, hψl q.1]⟩
  have hLU : lowerPotential w y l ≤ upperPotential w x u :=
    (hL' ⟨hψ, hψl⟩).trans (hU' ⟨hψ, hψu⟩)
  ext r
  constructor
  · rintro ⟨φ, ⟨hφ, hu, hl⟩, rfl⟩
    exact ⟨hL' ⟨hφ, hl⟩ t, hU' ⟨hφ, hu⟩ t⟩
  · rintro ⟨hr, hr'⟩
    -- lower the greatest potential until its value at `t` is `r`, but not below the least one
    refine ⟨fun s ↦ max (lowerPotential w y l s)
      (upperPotential w x u s - (upperPotential w x u t - r)), ⟨fun {a b} e ↦ ?_, fun i ↦ ?_,
      fun j ↦ (hLl j).trans (le_max_left _ _)⟩, by simpa using hr⟩
    · rw [sub_le_iff_le_add, ← max_add_add_left]
      exact max_le_max (by linarith [hL e]) (by linarith [hU e])
    · exact max_le ((hLU _).trans (hUu i)) (by linarith [hUu i])

end Bounds

/-- With the single upper bound `0` at an anchor, `upperPotential` is `pathPotential`. -/
theorem upperPotential_unit (a t : V) [Nonempty (Path a t)] (h : HasNoNegativeCycle w)
    (q : Path t a) : upperPotential w (fun _ : Unit ↦ a) (fun _ ↦ 0) t = pathPotential w a t := by
  have : Nonempty (Σ _ : Unit, Path a t) := ⟨⟨(), Classical.arbitrary _⟩⟩
  refine le_antisymm (le_ciInf fun p ↦ ?_) (le_ciInf fun p ↦ ?_)
  · refine (ciInf_le ⟨-q.addWeight w, Set.forall_mem_range.2 fun r ↦ ?_⟩
      (⟨(), p⟩ : Σ _ : Unit, Path a t)).trans_eq (zero_add _)
    simpa using h.neg_addWeight_le q r.2
  · simpa using h.pathPotential_le q p.2

/-- On a strongly connected quiver, `upperPotential` is an infimum of path potentials. -/
theorem upperPotential_eq (hV : IsStronglyConnected V) (h : HasNoNegativeCycle w) {ι : Type*}
    [Nonempty ι] (x : ι → V) (u : ι → ℝ) (t : V)
    (hb : BddBelow (Set.range fun q : Σ i, Path (x i) t ↦ u q.1 + q.2.addWeight w)) :
    upperPotential w x u t = ⨅ i, u i + pathPotential w (x i) t := by
  have hp i := hV (x i) t
  have : Nonempty (Σ i, Path (x i) t) := ⟨⟨Classical.arbitrary _, (hp _).some⟩⟩
  have hb' : BddBelow (Set.range fun i ↦ u i + pathPotential w (x i) t) := by
    obtain ⟨m, hm⟩ := hb
    refine ⟨m, Set.forall_mem_range.2 fun i ↦ ?_⟩
    rw [← sub_le_iff_le_add']
    exact le_ciInf fun p ↦ by have := hm ⟨⟨i, p⟩, rfl⟩; dsimp only at this; linarith
  refine le_antisymm (le_ciInf fun i ↦ ?_) (le_ciInf fun q ↦ ?_)
  · rw [← sub_le_iff_le_add']
    exact le_ciInf fun p ↦ by
      have : upperPotential w x u t ≤ _ := ciInf_le hb ⟨i, p⟩
      dsimp only at this; linarith
  · linarith [ciInf_le hb' q.1, h.pathPotential_le (hV t (x q.1)).some q.2]

/-- On a strongly connected quiver, `lowerPotential` is a supremum involving path potentials. -/
theorem lowerPotential_eq (hV : IsStronglyConnected V) (h : HasNoNegativeCycle w) {ι : Type*}
    [Nonempty ι] (x : ι → V) (l : ι → ℝ) (t : V)
    (hb : BddAbove (Set.range fun q : Σ i, Path t (x i) ↦ l q.1 - q.2.addWeight w)) :
    lowerPotential w x l t = ⨆ i, l i - pathPotential w t (x i) := by
  have hp i := hV t (x i)
  have : Nonempty (Σ i, Path t (x i)) := ⟨⟨Classical.arbitrary _, (hp _).some⟩⟩
  have hb' : BddAbove (Set.range fun i ↦ l i - pathPotential w t (x i)) := by
    obtain ⟨m, hm⟩ := hb
    refine ⟨m, Set.forall_mem_range.2 fun i ↦ ?_⟩
    rw [sub_le_comm]
    exact le_ciInf fun p ↦ by have := hm ⟨⟨i, p⟩, rfl⟩; dsimp only at this; linarith
  refine le_antisymm (ciSup_le fun q ↦ ?_) (ciSup_le fun i ↦ ?_)
  · linarith [le_ciSup hb' q.1, h.pathPotential_le (hV (x q.1) t).some q.2]
  · rw [sub_le_comm]
    exact le_ciInf fun p ↦ by
      have : _ ≤ lowerPotential w x l t := le_ciSup hb ⟨i, p⟩
      dsimp only at this; linarith

namespace Complete

variable {α ι : Type*} {c : α → α → ℝ}

/-- Under the triangle inequality no path is shorter than the direct arrow. -/
theorem le_addWeight (h0 : ∀ a, c a a = 0) (ht : ∀ a b d, c a d ≤ c a b + c b d)
    {a b : Complete α} (p : Path a b) : c a.as b.as ≤ p.addWeight (weight c) := by
  induction p with
  | nil => simp [h0]
  | cons p e ih =>
    rw [Path.addWeight_cons, weight_apply]
    exact (ht _ _ _).trans (add_le_add_left ih _)

/-- Interval bounds for a cost function with the triangle inequality. Only direct comparisons
are needed, and there may be no bounds at all. -/
theorem exists_mem_Icc_iff (h0 : ∀ a, c a a = 0) (ht : ∀ a b d, c a d ≤ c a b + c b d)
    (x : ι → α) (l u : ι → ℝ) :
    (∃ f : α → ℝ, (∀ a b, f b - f a ≤ c a b) ∧ ∀ i, f (x i) ∈ Set.Icc (l i) (u i)) ↔
      ∀ i j, l j - u i ≤ c (x i) (x j) := by
  constructor
  · rintro ⟨f, hf, hx⟩ i j
    linarith [hf (x i) (x j), (hx i).2, (hx j).1]
  · intro h
    rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
    · rcases isEmpty_or_nonempty α with _ | ⟨⟨a₀⟩⟩
      · exact ⟨fun _ ↦ 0, isEmptyElim, isEmptyElim⟩
      · exact ⟨c a₀, fun a b ↦ by linarith [ht a₀ a b], isEmptyElim⟩
    · obtain ⟨φ, hφ, hu, hl⟩ := (exists_potential_bounds_iff (w := weight c)
        (x := fun i ↦ mk (x i)) (y := fun i ↦ mk (x i)) (l := l) (u := u)
        (fun _ ↦ ⟨i₀, inferInstance⟩) fun _ ↦ ⟨i₀, inferInstance⟩).2
        fun i j p ↦ (h i j).trans (le_addWeight h0 ht p)
      exact ⟨fun a ↦ φ ⟨a⟩, fun a b ↦ hφ (s := ⟨a⟩) (t := ⟨b⟩) (), fun i ↦ ⟨hl i, hu i⟩⟩

end Complete

end Quiver

end
