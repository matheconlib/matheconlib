/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib.FairDivision
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Maximin share checks

Public API pins and concrete checks of the gap from proportional share, the bound for
signed item weights, and the MMS guarantee of a proportional allocation.
-/

-- This module only contains examples and private definitions.
set_option linter.privateModule false

open MathEconLib.FairDivision

namespace FairDivisionMaximinShare

section Compatibility

variable {I Good : Type*} [Fintype I] [DecidableEq I] {G : Finset Good}

example (A : Alloc G I) (w : I → Good → ℝ) (i j : I) :
    minBundleValue A w i ≤ bundleValue w i (bundle A j) :=
  minBundleValue_le A w i j

example (A : Alloc G I) (w : I → Good → ℝ) (i : I) (x : ℝ) :
    x ≤ minBundleValue A w i ↔ ∀ j, x ≤ bundleValue w i (bundle A j) :=
  le_minBundleValue_iff A w i

example (A : Alloc G I) (w : I → Good → ℝ) (i : I) :
    minBundleValue A w i ≤ mmsValue G w i :=
  le_mmsValue A w i

example (w : I → Good → ℝ) (i : I) :
    ∃ A : Alloc G I, minBundleValue A w i = mmsValue G w i :=
  exists_minBundleValue_eq_mmsValue G w i

example (w : I → Good → ℝ) (i : I) :
    mmsValue G w i ≤ bundleValue w i G / Fintype.card I :=
  mmsValue_le_proportional_share_additive G w i

example (A : Alloc G I) (w : I → Good → ℝ) :
    IsProportional G w A ↔ ∀ i, bundleValue w i G / Fintype.card I ≤ bundleValue w i (bundle A i) :=
  Iff.rfl

example (A : Alloc G I) (w : I → Good → ℝ) (α : ℝ) :
    IsAlphaMMS α G w A ↔ ∀ i, α * mmsValue G w i ≤ bundleValue w i (bundle A i) :=
  Iff.rfl

example {w : I → Good → ℝ} (hw : NonnegOn G w) (i : I) : 0 ≤ mmsValue G w i :=
  hw.mmsValue_nonneg i

example {A : Alloc G I} {w : I → Good → ℝ} {α : ℝ}
    (h : IsProportional G w A) (hw : NonnegOn G w) (hα : α ≤ 1) : IsAlphaMMS α G w A :=
  h.isAlphaMMS_additive hw hα

example (A : Alloc G I) (w : I → Good → ℝ) (i : I) {x : ℝ}
    (h : ∀ j, bundleValue w i (bundle A j) = x) : mmsValue G w i = x :=
  mmsValue_eq_of_equal_bundles A w i h

end Compatibility

private abbrev one : Finset (Fin 1) := {0}

private abbrev unitValue {Good : Type*} : Fin 2 → Good → ℝ := fun _ _ ↦ 1

/-- One unit-valued good and two agents give zero MMS and a positive proportional share. -/
example (i : Fin 2) : mmsValue one unitValue i = 0 ∧
    0 < bundleValue unitValue i one / Fintype.card (Fin 2) := by
  constructor
  · obtain ⟨A, hA⟩ := exists_minBundleValue_eq_mmsValue one unitValue i
    rw [← hA]
    have hcard : (bundle A 0).card + (bundle A 1).card = 1 := by
      simpa [one, Fin.sum_univ_two] using sum_card_bundle A
    have hzero : (bundle A 0).card = 0 ∨ (bundle A 1).card = 0 := by omega
    obtain ⟨j, hj⟩ : ∃ j, bundle A j = ∅ := hzero.elim
      (fun h ↦ ⟨0, Finset.card_eq_zero.mp h⟩) (fun h ↦ ⟨1, Finset.card_eq_zero.mp h⟩)
    have hle := minBundleValue_le A unitValue i j
    rw [hj, bundleValue_empty] at hle
    have hw : NonnegOn one unitValue := fun _ _ _ ↦ zero_le_one
    exact le_antisymm hle ((le_minBundleValue_iff A unitValue i).2 fun k ↦
      hw.bundleValue_nonneg (bundle_subset A k))
  · norm_num [one, unitValue, bundleValue]

private abbrev two : Finset (Fin 2) := Finset.univ

private abbrev splitAlloc : Alloc two (Fin 2) := fun g ↦ g

private theorem bundle_splitAlloc (j : Fin 2) : bundle splitAlloc j = {j} := by
  fin_cases j <;> decide

private abbrev choreValue : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ -1

/-- Splitting two items of value `-1` attains the proportional-share bound. -/
example (i : Fin 2) : mmsValue two choreValue i = -1 := by
  have hshare : bundleValue choreValue i two / Fintype.card (Fin 2) = -1 := by
    norm_num [two, choreValue, bundleValue, Fin.sum_univ_two]
  have hupper := mmsValue_le_proportional_share_additive two choreValue i
  rw [hshare] at hupper
  have hlower : -1 ≤ minBundleValue splitAlloc choreValue i :=
    (le_minBundleValue_iff splitAlloc choreValue i).2 fun j ↦ by
      simp [bundle_splitAlloc, bundleValue, choreValue]
  exact le_antisymm hupper (hlower.trans (le_mmsValue splitAlloc choreValue i))

/-- Splitting two unit-valued goods is proportional and gives each agent its full MMS. -/
example : IsAlphaMMS 1 two unitValue splitAlloc := by
  have hp : IsProportional two unitValue splitAlloc := by
    intro i
    norm_num [two, bundle_splitAlloc, bundleValue, unitValue, Fin.sum_univ_two]
  have hw : NonnegOn two unitValue := fun _ _ _ ↦ zero_le_one
  exact hp.isAlphaMMS_additive hw le_rfl

end FairDivisionMaximinShare
