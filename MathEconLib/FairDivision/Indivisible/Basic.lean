/-
Copyright (c) 2026 tonerio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: tonerio
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators

/-!
# Allocations of indivisible goods

An allocation of a finite set `G` of goods, drawn from an arbitrary ambient type, records the
owner of every available good. Completeness and disjointness therefore hold by construction:
bundles are the fibres of the owner map, and they partition `G`.

Agents value bundles additively through item weights `w : I → Good → ℝ`. Nonnegativity of the
weights on `G` is a separate hypothesis, `NonnegOn`, so that each result states where it is used.

## Main definitions

* `Alloc G I`: the owner of each good in `G`.
* `bundle A i`: the goods that agent `i` receives under `A`.
* `bundleValue w i B`: agent `i`'s additive value of the bundle `B`.
* `NonnegOn G w`: every agent's weight is nonnegative on the available goods.

## Main statements

* `disjoint_bundle`, `biUnion_bundle`: distinct bundles are disjoint and together they are `G`.
* `sum_sum_bundle`, `sum_card_bundle`, `sum_bundleValue_bundle`: conservation across bundles.

## Tags

indivisible goods, fair division, allocation, additive valuation
-/

@[expose] public section

namespace MathEconLib.FairDivision

variable {I Good : Type*} {G : Finset Good}

/-- A complete allocation of the available goods `G` among the agents `I`: the owner of each
good. Every good has exactly one owner, so feasibility needs no separate hypothesis. -/
abbrev Alloc (G : Finset Good) (I : Type*) := ↥G → I

section Bundle

variable [DecidableEq I]

/-- The goods that agent `i` receives under the allocation `A`. -/
def bundle (A : Alloc G I) (i : I) : Finset Good :=
  (Finset.univ.filter fun g ↦ A g = i).map (Function.Embedding.subtype _)

theorem mem_bundle {A : Alloc G I} {i : I} {g : Good} :
    g ∈ bundle A i ↔ ∃ h : g ∈ G, A ⟨g, h⟩ = i := by
  simp [bundle]

/-- An available good belongs to the bundle of its owner and to no other bundle. -/
@[simp]
theorem coe_mem_bundle {A : Alloc G I} {i : I} {g : ↥G} : (g : Good) ∈ bundle A i ↔ A g = i := by
  simp [mem_bundle]

theorem bundle_subset (A : Alloc G I) (i : I) : bundle A i ⊆ G :=
  fun _ hg ↦ (mem_bundle.1 hg).1

theorem disjoint_bundle (A : Alloc G I) {i j : I} (hij : i ≠ j) :
    Disjoint (bundle A i) (bundle A j) := by
  refine Finset.disjoint_left.2 fun g hi hj ↦ ?_
  obtain ⟨_, hi⟩ := mem_bundle.1 hi
  obtain ⟨_, hj⟩ := mem_bundle.1 hj
  exact hij (hi.symm.trans hj)

theorem pairwiseDisjoint_bundle (A : Alloc G I) (s : Set I) : s.PairwiseDisjoint (bundle A) :=
  fun _ _ _ _ hij ↦ disjoint_bundle A hij

/-- The bundles exhaust the available goods. -/
theorem biUnion_bundle [Fintype I] [DecidableEq Good] (A : Alloc G I) :
    Finset.univ.biUnion (bundle A) = G := by
  ext g
  simp [mem_bundle]

/-- An allocation is determined by its bundles. -/
theorem eq_of_bundle_eq {A B : Alloc G I} (h : ∀ i, bundle A i = bundle B i) : A = B := by
  funext g
  exact (coe_mem_bundle.1 (h (A g) ▸ coe_mem_bundle.2 rfl)).symm

/-- A sum over all bundles is a sum over the available goods. -/
theorem sum_sum_bundle [Fintype I] {M : Type*} [AddCommMonoid M] (A : Alloc G I) (f : Good → M) :
    ∑ i, ∑ g ∈ bundle A i, f g = ∑ g ∈ G, f g := by
  simp only [bundle, Finset.sum_map, Function.Embedding.subtype_apply]
  rw [Finset.sum_fiberwise Finset.univ A fun g ↦ f g]
  exact G.sum_coe_sort f

theorem sum_card_bundle [Fintype I] (A : Alloc G I) : ∑ i, (bundle A i).card = G.card := by
  simpa only [Finset.card_eq_sum_ones] using sum_sum_bundle A fun _ ↦ 1

end Bundle

section Value

/-- Agent `i`'s additive value of the bundle `B` under the item weights `w`. -/
def bundleValue (w : I → Good → ℝ) (i : I) (B : Finset Good) : ℝ :=
  ∑ g ∈ B, w i g

/-- Every agent assigns a nonnegative weight to every available good. -/
def NonnegOn (G : Finset Good) (w : I → Good → ℝ) : Prop :=
  ∀ i, ∀ g ∈ G, 0 ≤ w i g

variable {w : I → Good → ℝ} {i : I} {B C : Finset Good}

@[simp]
theorem bundleValue_empty (w : I → Good → ℝ) (i : I) : bundleValue w i ∅ = 0 :=
  Finset.sum_empty

theorem bundleValue_erase_add [DecidableEq Good] {g : Good} (hg : g ∈ B) :
    bundleValue w i (B.erase g) + w i g = bundleValue w i B :=
  Finset.sum_erase_add B (w i) hg

theorem NonnegOn.bundleValue_nonneg (hw : NonnegOn G w) (hB : B ⊆ G) : 0 ≤ bundleValue w i B :=
  Finset.sum_nonneg fun g hg ↦ hw i g (hB hg)

theorem NonnegOn.bundleValue_mono (hw : NonnegOn G w) (hBC : B ⊆ C) (hC : C ⊆ G) :
    bundleValue w i B ≤ bundleValue w i C :=
  Finset.sum_le_sum_of_subset_of_nonneg hBC fun g hg _ ↦ hw i g (hC hg)

/-- Additive value is conserved: the values of all bundles add up to the value of `G`. -/
theorem sum_bundleValue_bundle [DecidableEq I] [Fintype I] (A : Alloc G I) (w : I → Good → ℝ)
    (i : I) : ∑ j, bundleValue w i (bundle A j) = bundleValue w i G :=
  sum_sum_bundle A (w i)

end Value

end MathEconLib.FairDivision
