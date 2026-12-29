/-
Copyright (c) 2026 Bo Cowgill, Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill, Yuanhongde Wang
-/
module

public import MathEconLib.FairDivision.Indivisible.Fairness

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Pi

/-!
# Maximin share for indivisible goods

An agent evaluates a complete allocation by the value of its least valuable bundle, using that
agent's own item weights for every bundle. The agent's maximin share is the maximum of these
minima over all complete allocations. Empty bundles are allowed. The evaluating agent witnesses
that there is at least one bundle and at least one complete allocation.

`IsAlphaMMS` asks that each agent receive at least the fraction `α` of its maximin share.
The usual approximation range is `0 ≤ α ≤ 1`. With nonnegative item weights, proportionality
implies this guarantee for every `α ≤ 1`.

## Main statements

* `le_mmsValue`: every complete allocation's least bundle value is at most the maximin share.
* `exists_minBundleValue_eq_mmsValue`: a complete allocation attains the maximin share.
* `mmsValue_le_proportional_share_additive`: the maximin share is at most the proportional share,
  including for signed item weights.
* `mmsValue_eq_of_equal_bundles`: a partition into equally valued bundles certifies exact MMS.
* `NonnegOn.mmsValue_nonneg`: nonnegative weights on the available goods give nonnegative MMS.
* `IsProportional.isAlphaMMS_additive`: proportionality implies the fractional MMS guarantee.

## References

* Eric Budish (2011), *The combinatorial assignment problem: Approximate competitive equilibrium
  from equal incomes*, *Journal of Political Economy* **119**(6), 1061–1103.
  [DOI: 10.1086/664613](https://doi.org/10.1086/664613).
* Lean 4 prior art: EconCSLib contributors,
  [`EconCSLib.SocialChoice.FairDivision.Indivisible.MMS`](https://github.com/gametheoryinlean/EconCSLib/blob/7cf3a05abbad108bdda61e018444aa58995e47cc/EconCSLib/SocialChoice/FairDivision/Indivisible/MMS.lean)
  (commit `7cf3a05`, `mmsValue`, `mmsValue_le_proportional_share_additive`, `IsAlphaMMS`, and
  `IsProportional.isAlphaMMS_additive`).

## Tags

maximin share, indivisible goods, fair division, proportional share
-/

@[expose] public section

namespace MathEconLib.FairDivision

variable {I Good : Type*} [Fintype I] [DecidableEq I] {G : Finset Good}

/-- Agent `i`'s value of the least valuable bundle in the complete allocation `A`. -/
noncomputable def minBundleValue (A : Alloc G I) (w : I → Good → ℝ) (i : I) : ℝ :=
  Finset.univ.inf' ⟨i, Finset.mem_univ i⟩ (fun j ↦ bundleValue w i (bundle A j))

/-- Agent `i`'s maximin share, the best least-bundle value over all complete allocations. -/
noncomputable def mmsValue (G : Finset Good) (w : I → Good → ℝ) (i : I) : ℝ := by
  classical
  exact Finset.univ.sup' ⟨(fun _ ↦ i : Alloc G I), Finset.mem_univ _⟩
    (fun A ↦ minBundleValue A w i)

/-- Every agent receives at least `α` times its maximin share in the complete allocation `A`. -/
def IsAlphaMMS (α : ℝ) (G : Finset Good) (w : I → Good → ℝ) (A : Alloc G I) : Prop :=
  ∀ i, α * mmsValue G w i ≤ bundleValue w i (bundle A i)

theorem minBundleValue_le (A : Alloc G I) (w : I → Good → ℝ) (i j : I) :
    minBundleValue A w i ≤ bundleValue w i (bundle A j) :=
  Finset.inf'_le _ (Finset.mem_univ j)

theorem le_minBundleValue_iff (A : Alloc G I) (w : I → Good → ℝ) (i : I) {x : ℝ} :
    x ≤ minBundleValue A w i ↔ ∀ j, x ≤ bundleValue w i (bundle A j) :=
  ⟨fun h j ↦ h.trans (minBundleValue_le A w i j),
    fun h ↦ Finset.le_inf' _ _ fun j _ ↦ h j⟩

theorem le_mmsValue (A : Alloc G I) (w : I → Good → ℝ) (i : I) :
    minBundleValue A w i ≤ mmsValue G w i := by
  classical
  exact Finset.le_sup' (fun B : Alloc G I ↦ minBundleValue B w i) (Finset.mem_univ A)

/-- Some complete allocation attains agent `i`'s maximin share as its least bundle value. -/
theorem exists_minBundleValue_eq_mmsValue (G : Finset Good) (w : I → Good → ℝ) (i : I) :
    ∃ A : Alloc G I, minBundleValue A w i = mmsValue G w i := by
  classical
  obtain ⟨A, _, hA⟩ := Finset.exists_mem_eq_sup'
    (⟨(fun _ ↦ i : Alloc G I), Finset.mem_univ _⟩ : (Finset.univ : Finset (Alloc G I)).Nonempty)
    (fun A ↦ minBundleValue A w i)
  exact ⟨A, hA.symm⟩

/-- The least bundle value is at most the average in every complete allocation, so the same
bound holds for the maximin share. -/
theorem mmsValue_le_proportional_share_additive (G : Finset Good) (w : I → Good → ℝ) (i : I) :
    mmsValue G w i ≤ bundleValue w i G / Fintype.card I := by
  obtain ⟨A, hA⟩ := exists_minBundleValue_eq_mmsValue G w i
  have hcard : (0 : ℝ) < Fintype.card I :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)
  rw [← hA, le_div_iff₀ hcard]
  calc minBundleValue A w i * (Fintype.card I : ℝ) =
        ∑ _j : I, minBundleValue A w i := by simp [nsmul_eq_mul, mul_comm]
    _ ≤ ∑ j : I, bundleValue w i (bundle A j) :=
      Finset.sum_le_sum fun j _ ↦ minBundleValue_le A w i j
    _ = bundleValue w i G := sum_bundleValue_bundle A w i

/-- A single complete allocation in which agent `i` values every bundle at `x` certifies
that agent's exact maximin share. This works for signed weights, including negated costs.
The allocation may depend on the evaluating agent. -/
theorem mmsValue_eq_of_equal_bundles (A : Alloc G I) (w : I → Good → ℝ) (i : I) {x : ℝ}
    (h : ∀ j, bundleValue w i (bundle A j) = x) : mmsValue G w i = x := by
  apply le_antisymm
  · have hcard : (0 : ℝ) < Fintype.card I :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)
    apply (mmsValue_le_proportional_share_additive G w i).trans
    rw [div_le_iff₀ hcard, ← sum_bundleValue_bundle A w i]
    simp [h, nsmul_eq_mul, mul_comm]
  · exact ((le_minBundleValue_iff A w i).2 fun j ↦ (h j).ge).trans (le_mmsValue A w i)

/-- With nonnegative item weights on the available goods, every agent's MMS is nonnegative. -/
theorem NonnegOn.mmsValue_nonneg {w : I → Good → ℝ} (hw : NonnegOn G w) (i : I) :
    0 ≤ mmsValue G w i := by
  obtain ⟨A, hA⟩ := exists_minBundleValue_eq_mmsValue G w i
  rw [← hA]
  exact (le_minBundleValue_iff A w i).2 fun j ↦ hw.bundleValue_nonneg (bundle_subset A j)

/-- For nonnegative item weights, a proportional allocation gives each agent at least
`α` times its maximin share for every `α ≤ 1`. -/
theorem IsProportional.isAlphaMMS_additive {w : I → Good → ℝ} {A : Alloc G I} {α : ℝ}
    (h : IsProportional G w A) (hw : NonnegOn G w) (hα : α ≤ 1) : IsAlphaMMS α G w A := by
  intro i
  calc α * mmsValue G w i ≤ 1 * mmsValue G w i :=
        mul_le_mul_of_nonneg_right hα (hw.mmsValue_nonneg i)
    _ = mmsValue G w i := one_mul _
    _ ≤ bundleValue w i G / Fintype.card I := mmsValue_le_proportional_share_additive G w i
    _ ≤ bundleValue w i (bundle A i) := h i

end MathEconLib.FairDivision
