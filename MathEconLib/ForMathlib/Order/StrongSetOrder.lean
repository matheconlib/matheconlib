/-
Copyright (c) 2026 Arthur Freitas Ramos, David Barros Hulak,
  Ruy Jose Guerra Barretto de Queiroz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy Jose Guerra Barretto de Queiroz
-/
module

public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Preorder.Chain
public import Mathlib.Order.SupClosed

/-!
# The strong set order

Veinott's strong set order compares subsets of a lattice. A set `A` lies below a set `B` when,
for all `a ∈ A` and `b ∈ B`, the meet `a ⊓ b` lies in `A` and the join `a ⊔ b` lies in `B`.
Monotone comparative statics compares sets of maximizers in this order.

## Main definitions

* `StrongSetLE A B`: `A` lies below `B` in the strong set order.

## Main statements

* `strongSetLE_self_iff`: a set lies below itself exactly when it is a sublattice.
* `StrongSetLE.trans`: the relation is transitive through a nonempty middle set.
* `strongSetLE_singleton_iff`: singletons compare as their elements do.
* `StrongSetLE.inter`: intersecting two strongly ordered pairs gives a strongly ordered pair.
* `strongSetLE_Ici`, `strongSetLE_Iic`, `strongSetLE_Icc`: intervals whose endpoints rise are
  strongly ordered.
* `strongSetLE_pair_inf_sup`: the two-point sets `{a ⊓ b, a}` and `{b, a ⊔ b}` are strongly
  ordered.
* `IsChain.isSublattice`: every chain is a sublattice.

## Implementation notes

`StrongSetLE` is a relation, not an order on `Set X`. It is reflexive exactly on sublattices and
transitive through nonempty sets. The empty set lies both below and above every set, so in a
lattice with two distinct elements, transitivity through `∅` fails.

## References

Paul Milgrom and Chris Shannon (1994), *Monotone Comparative Statics*, *Econometrica* **62**(1),
157–180, p. 159. [DOI: 10.2307/2951479](https://doi.org/10.2307/2951479).

The definition and the singleton and two-point lemmas are ported from
[milgrom-shannon-monotonicity-lean](https://github.com/Arthur742Ramos/milgrom-shannon-monotonicity-lean/tree/50a69ed78003a84ea849ed72dd24e0146829c4a6)
by the same authors.

## Tags

strong set order, Veinott order, sublattice, monotone comparative statics
-/

@[expose] public section

section Lattice

variable {X : Type*} [Lattice X] {A B C D S : Set X} {a a' b b' : X}

/-- Veinott's strong set order: `A` lies below `B` when, for all `a ∈ A` and `b ∈ B`, the meet
`a ⊓ b` lies in `A` and the join `a ⊔ b` lies in `B`. -/
def StrongSetLE (A B : Set X) : Prop :=
  ∀ ⦃a⦄, a ∈ A → ∀ ⦃b⦄, b ∈ B → a ⊓ b ∈ A ∧ a ⊔ b ∈ B

namespace StrongSetLE

theorem inf_mem (h : StrongSetLE A B) (ha : a ∈ A) (hb : b ∈ B) : a ⊓ b ∈ A :=
  (h ha hb).1

theorem sup_mem (h : StrongSetLE A B) (ha : a ∈ A) (hb : b ∈ B) : a ⊔ b ∈ B :=
  (h ha hb).2

/-- Least elements respect the strong set order, via the meet. -/
theorem isLeast_le (h : StrongSetLE A B) (ha : IsLeast A a) (hb : IsLeast B b) : a ≤ b :=
  (ha.2 (h.inf_mem ha.1 hb.1)).trans inf_le_right

/-- Greatest elements respect the strong set order, via the join. -/
theorem isGreatest_le (h : StrongSetLE A B) (ha : IsGreatest A a) (hb : IsGreatest B b) : a ≤ b :=
  le_sup_left.trans (hb.2 (h.sup_mem ha.1 hb.1))

/-- The strong set order is transitive through a nonempty middle set. -/
theorem trans (hAB : StrongSetLE A B) (hBC : StrongSetLE B C) (hB : B.Nonempty) :
    StrongSetLE A C := by
  obtain ⟨b, hb⟩ := hB
  intro a ha c hc
  refine ⟨?_, ?_⟩
  · simpa [← inf_assoc] using hAB.inf_mem ha (hBC.inf_mem (hAB.sup_mem ha hb) hc)
  · simpa [sup_assoc] using hBC.sup_mem (hAB.sup_mem ha (hBC.inf_mem hb hc)) hc

/-- Intersecting two strongly ordered pairs gives a strongly ordered pair. -/
theorem inter (hAB : StrongSetLE A B) (hCD : StrongSetLE C D) :
    StrongSetLE (A ∩ C) (B ∩ D) := fun _ ha _ hb ↦
  ⟨⟨hAB.inf_mem ha.1 hb.1, hCD.inf_mem ha.2 hb.2⟩,
    ⟨hAB.sup_mem ha.1 hb.1, hCD.sup_mem ha.2 hb.2⟩⟩

end StrongSetLE

@[simp]
theorem empty_strongSetLE (B : Set X) : StrongSetLE ∅ B := fun _ ha ↦ ha.elim

@[simp]
theorem strongSetLE_empty (A : Set X) : StrongSetLE A ∅ := fun _ _ _ hb ↦ hb.elim

/-- A set lies below itself in the strong set order exactly when it is a sublattice. -/
theorem strongSetLE_self_iff : StrongSetLE S S ↔ IsSublattice S :=
  ⟨fun h ↦ ⟨fun _ ha _ hb ↦ h.sup_mem ha hb, fun _ ha _ hb ↦ h.inf_mem ha hb⟩,
    fun h _ ha _ hb ↦ ⟨h.infClosed ha hb, h.supClosed ha hb⟩⟩

alias ⟨StrongSetLE.isSublattice, IsSublattice.strongSetLE_self⟩ := strongSetLE_self_iff

/-- Singletons are strongly ordered exactly when their elements are ordered. -/
@[simp]
theorem strongSetLE_singleton_iff : StrongSetLE {a} {b} ↔ a ≤ b := by
  refine ⟨fun h ↦ inf_eq_left.mp (h.inf_mem rfl rfl), fun hab x hx y hy ↦ ?_⟩
  rw [Set.mem_singleton_iff] at hx hy
  subst hx hy
  exact ⟨inf_eq_left.mpr hab, sup_eq_right.mpr hab⟩

/-- Upper closed intervals are strongly ordered when their endpoints are ordered. -/
theorem strongSetLE_Ici (h : a ≤ a') : StrongSetLE (Set.Ici a) (Set.Ici a') :=
  fun _ hx _ hy ↦ ⟨le_inf hx (h.trans hy), hy.trans le_sup_right⟩

/-- Lower closed intervals are strongly ordered when their endpoints are ordered. -/
theorem strongSetLE_Iic (h : b ≤ b') : StrongSetLE (Set.Iic b) (Set.Iic b') :=
  fun _ hx _ hy ↦ ⟨inf_le_left.trans hx, sup_le (hx.trans h) hy⟩

/-- Closed intervals are strongly ordered when both endpoints are ordered. -/
theorem strongSetLE_Icc (ha : a ≤ a') (hb : b ≤ b') :
    StrongSetLE (Set.Icc a b) (Set.Icc a' b') := by
  simpa only [Set.Ici_inter_Iic] using (strongSetLE_Ici ha).inter (strongSetLE_Iic hb)

/-- The pair `{a ⊓ b, a}` lies below the pair `{b, a ⊔ b}`. -/
theorem strongSetLE_pair_inf_sup (a b : X) :
    StrongSetLE ({a ⊓ b, a} : Set X) {b, a ⊔ b} := by
  intro x hx y hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [inf_le_right, le_sup_left]

end Lattice

section Chain

variable {α : Type*}

/-- Every chain is closed under binary joins. -/
@[to_dual /-- Every chain is closed under binary meets. The chain is for `≥`; for a chain `hs`
for `≤`, use `hs.symm.infClosed`. -/]
theorem IsChain.supClosed [SemilatticeSup α] {s : Set α} (hs : IsChain (· ≤ ·) s) :
    SupClosed s := by
  intro a ha b hb
  rcases hs.total ha hb with h | h
  · rwa [sup_eq_right.mpr h]
  · rwa [sup_eq_left.mpr h]

/-- Every chain is a sublattice. -/
theorem IsChain.isSublattice [Lattice α] {s : Set α} (hs : IsChain (· ≤ ·) s) :
    IsSublattice s :=
  ⟨hs.supClosed, hs.symm.infClosed⟩

end Chain
