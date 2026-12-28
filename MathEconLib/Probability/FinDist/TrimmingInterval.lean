/-
Copyright (c) 2026 Sven Hardy Benson, Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson, Tetsuya Kaji
-/
module

public import MathEconLib.Probability.FinDist.Lorenz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Totals attainable by a subpopulation of given mass

A subpopulation makes up a known fraction `p` of a population whose distribution of `f` is known,
but its members are not identified. How much of the total of `f` can it carry? The least amount is
the bottom mass `d.bottomMass f p` of the generalized Lorenz curve. The greatest amount is what
remains after the bottom mass at `1 - p` is removed. Every amount in between is possible.

A subpopulation is a partial weight, so it may take only part of an outcome with positive
probability. The function `f` may be negative.

## Main statements

* `FinDist.convex_partialWeights`: The partial weights of a given mass form a convex set.
* `FinDist.sub_mem_partialWeights`: The complement of a partial weight is a partial weight.
* `FinDist.image_partialWeights`: The attainable totals form a closed interval.

## Implementation notes

The complement argument and the sharp interval come from Sven Hardy Benson's example on backup
care, [#997](https://github.com/matheconlib/matheconlib/pull/997).

## Tags

trimming, partial identification, generalized Lorenz curve, finite distribution
-/

@[expose] public section

namespace MathEconLib.Probability.FinDist

variable {α : Type*} [Fintype α] (d : FinDist α) (f : α → ℝ)

/-- The partial weights of a given mass form a convex set. -/
theorem convex_partialWeights (p : ℝ) : Convex ℝ (d.partialWeights p) := by
  rintro u ⟨hu0, hud, hus⟩ v ⟨hv0, hvd, hvs⟩ s t hs ht hst
  refine ⟨fun a ↦ add_nonneg (mul_nonneg hs (hu0 a)) (mul_nonneg ht (hv0 a)), fun a ↦ ?_, ?_⟩
  · calc s * u a + t * v a ≤ s * d.pmf a + t * d.pmf a :=
          add_le_add (mul_le_mul_of_nonneg_left (hud a) hs) (mul_le_mul_of_nonneg_left (hvd a) ht)
      _ = d.pmf a := by rw [← add_mul, hst, one_mul]
  · change ∑ a, (s * u a + t * v a) = p
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hus, hvs, ← add_mul, hst,
      one_mul]

/-- What a partial weight leaves behind is a partial weight of the complementary mass. -/
theorem sub_mem_partialWeights {p : ℝ} {w : α → ℝ} (hw : w ∈ d.partialWeights p) :
    (fun a ↦ d.pmf a - w a) ∈ d.partialWeights (1 - p) := by
  obtain ⟨h0, hd, hs⟩ := hw
  refine ⟨fun a ↦ sub_nonneg.2 (hd a), fun a ↦ sub_le_self _ (h0 a), ?_⟩
  rw [Finset.sum_sub_distrib, d.sum_one, hs]

/-- **Trimming.** The `f`-masses carried by the partial weights of mass `p` are exactly the numbers
between the bottom mass at `p` and the mean less the bottom mass at `1 - p`. -/
theorem image_partialWeights {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (fun w ↦ ∑ a, w a * f a) '' d.partialWeights p =
      Set.Icc (d.bottomMass f p) (d.expect f - d.bottomMass f (1 - p)) := by
  have hsub (w : α → ℝ) :
      ∑ a, (d.pmf a - w a) * f a = d.expect f - ∑ a, w a * f a := by
    simp only [sub_mul, Finset.sum_sub_distrib, expect, smul_eq_mul]
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨w, hw, rfl⟩
    have h := d.bottomMass_le f (d.sub_mem_partialWeights hw)
    rw [hsub] at h
    exact ⟨d.bottomMass_le f hw, by linarith⟩
  · obtain ⟨u, hu, eu⟩ := d.exists_mem_partialWeights_bottomMass_eq f hp
    obtain ⟨v, hv, ev⟩ := d.exists_mem_partialWeights_bottomMass_eq f
      (p := 1 - p) ⟨sub_nonneg.2 hp.2, sub_le_self _ hp.1⟩
    have hv' := d.sub_mem_partialWeights hv
    rw [sub_sub_cancel] at hv'
    have hconv : Convex ℝ ((fun w ↦ ∑ a, w a * f a) '' d.partialWeights p) := by
      refine (d.convex_partialWeights p).is_linear_image ⟨fun x y ↦ ?_, fun c x ↦ ?_⟩
      · simp [add_mul, Finset.sum_add_distrib]
      · simp [mul_assoc, Finset.mul_sum]
    exact hconv.ordConnected.out ⟨u, hu, eu.symm⟩ ⟨_, hv', by simp only [hsub, ev]⟩

end MathEconLib.Probability.FinDist
