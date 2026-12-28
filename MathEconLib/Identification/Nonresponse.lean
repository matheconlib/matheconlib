/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Identification
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sharp totals under survey nonresponse

The observation is the weighted contribution of respondents. Each missing household
has a known nonnegative weight and a closed outcome band. Arbitrary dependence is
allowed. With population weights normalized to one, the target is a mean.
This is a finite, heterogeneous-band version of worst-case missing-data bounds
(Manski, *Partial Identification of Probability Distributions*, 2003).
-/

public section

namespace MathEconLib.Identification.Nonresponse

variable {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {s : Finset ι} {w l u : ι → K}

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- A common interpolation fraction preserves the survey weights. -/
theorem interpolate (s : Finset ι) (w l u : ι → K) (a : K) :
    (∑ i ∈ s, w i * (l i + a * (u i - l i))) =
      (∑ i ∈ s, w i * l i) + a * ((∑ i ∈ s, w i * u i) - ∑ i ∈ s, w i * l i) := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Every intermediate total is realized, even when all positive-weight bands collapse. -/
theorem attain (hl : ∀ i ∈ s, l i ≤ u i) {t : K}
    (h₁ : (∑ i ∈ s, w i * l i) ≤ t) (h₂ : t ≤ ∑ i ∈ s, w i * u i) :
    ∃ y : ι → K, (∀ i ∈ s, l i ≤ y i ∧ y i ≤ u i) ∧ (∑ i ∈ s, w i * y i) = t := by
  let L := ∑ i ∈ s, w i * l i
  let U := ∑ i ∈ s, w i * u i
  rcases (h₁.trans h₂).eq_or_lt with he | ht
  · exact ⟨l, fun i hi ↦ ⟨le_rfl, hl i hi⟩, le_antisymm h₁ (h₂.trans he.ge)⟩
  have hd : 0 < U - L := sub_pos.mpr ht
  let a := (t - L) / (U - L)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr h₁) hd.le
  have hb : a ≤ 1 :=
    (div_le_iff₀ hd).mpr (by rw [one_mul]; exact sub_le_sub h₂ le_rfl)
  refine ⟨fun i ↦ l i + a * (u i - l i), ?_, ?_⟩
  · intro i hi
    have h := sub_nonneg.mpr (hl i hi)
    exact ⟨le_add_of_nonneg_right (mul_nonneg ha h), by
      linarith only [mul_le_mul_of_nonneg_right hb h]⟩
  · rw [interpolate]
    change L + (t - L) / (U - L) * (U - L) = t
    rw [div_mul_cancel₀ _ hd.ne']; ring

/-- Exact identified set for the population total given the observed contribution. -/
theorem sharp (hw : ∀ i ∈ s, 0 ≤ w i) (hl : ∀ i ∈ s, l i ≤ u i) (b : K) :
    identifiedSet {m : K × (ι → K) | ∀ i ∈ s, l i ≤ m.2 i ∧ m.2 i ≤ u i}
      Prod.fst (fun m ↦ m.1 + ∑ i ∈ s, w i * m.2 i) b =
      {t | b + (∑ i ∈ s, w i * l i) ≤ t ∧ t ≤ b + ∑ i ∈ s, w i * u i} := by
  ext t
  rw [mem_identifiedSet]
  constructor
  · rintro ⟨m, hm, rfl, rfl⟩
    exact ⟨add_le_add_right (Finset.sum_le_sum fun i hi ↦
      mul_le_mul_of_nonneg_left (hm i hi).1 (hw i hi)) _,
      add_le_add_right (Finset.sum_le_sum fun i hi ↦
      mul_le_mul_of_nonneg_left (hm i hi).2 (hw i hi)) _⟩
  · rintro ⟨h₁, h₂⟩
    obtain ⟨y, hy, he⟩ := attain (w := w) (t := t - b) hl (by linarith) (by linarith)
    exact ⟨(b, y), hy, rfl, by change b + (∑ i ∈ s, w i * y i) = t; rw [he]; ring⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The width is additive across missing records, giving the gain from resolving each band. -/
theorem width (s : Finset ι) (w l u : ι → K) (b : K) :
    (b + ∑ i ∈ s, w i * u i) - (b + ∑ i ∈ s, w i * l i) =
      ∑ i ∈ s, w i * (u i - l i) := by
  simp only [mul_sub, Finset.sum_sub_distrib, add_sub_add_left_eq_sub]

end MathEconLib.Identification.Nonresponse
