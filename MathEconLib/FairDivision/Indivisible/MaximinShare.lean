/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.FairDivision.Indivisible.Basic

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Pi

/-!
# Maximin share for indivisible goods

An agent evaluates a complete allocation by the value of its least valuable bundle, using that
agent's own item weights for every bundle. The agent's maximin share is the maximum of these
minima over all complete allocations. Empty bundles are allowed. The evaluating agent witnesses
that there is at least one bundle and at least one complete allocation.

## Main statements

* `le_mmsValue`: every complete allocation's least bundle value is at most the maximin share.
* `exists_minBundleValue_eq_mmsValue`: a complete allocation attains the maximin share.
* `mmsValue_le_proportional_share_additive`: the maximin share is at most the proportional share,
  including for signed item weights.

## References

* Eric Budish (2011), *The combinatorial assignment problem: Approximate competitive equilibrium
  from equal incomes*, *Journal of Political Economy* **119**(6), 1061–1103.
  [DOI: 10.1086/664613](https://doi.org/10.1086/664613).
* Lean 4 prior art: EconCSLib contributors,
  [`EconCSLib.SocialChoice.FairDivision.Indivisible.MMS`](https://github.com/gametheoryinlean/EconCSLib/blob/7cf3a05abbad108bdda61e018444aa58995e47cc/EconCSLib/SocialChoice/FairDivision/Indivisible/MMS.lean)
  (commit `7cf3a05`, `mmsValue` and `mmsValue_le_proportional_share_additive`).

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

end MathEconLib.FairDivision
