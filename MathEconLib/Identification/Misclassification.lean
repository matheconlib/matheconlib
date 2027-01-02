/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Identification
public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

/-!
# Binary program participation with reporting errors

A model records true take-up, false positive mass and false negative mass.
The two audit limits bound errors relative to the corresponding true group.
Using masses keeps the empty-group cases meaningful. No independence or validation
sample is assumed. The application is in the spirit of Molinari (2008),
*Partial identification of probability distributions with misclassified data*.
-/

public section

namespace MathEconLib.Identification.Misclassification

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {a b p q : K}

/-- At a fixed participation rate, invert the reporting equation by assigning
all disagreement to just one direction. -/
theorem feasible (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (∃ x y : K, (0 ≤ x ∧ x ≤ a * (1 - p)) ∧ (0 ≤ y ∧ y ≤ b * p) ∧ p + x - y = q) ↔
      p - b * p ≤ q ∧ q ≤ p + a * (1 - p) := by
  constructor
  · rintro ⟨x, y, ⟨hx, hx'⟩, ⟨hy, hy'⟩, rfl⟩
    constructor <;> linarith
  · rintro ⟨hl, hu⟩
    rcases le_total p q with h | h
    · exact ⟨q - p, 0, ⟨sub_nonneg.mpr h, by linarith⟩, ⟨le_refl _, mul_nonneg hb hp⟩,
        by linarith⟩
    · exact ⟨0, p - q, ⟨le_refl _, mul_nonneg ha (sub_nonneg.mpr hp')⟩,
        ⟨sub_nonneg.mpr h, by linarith⟩, by linarith⟩

/-- Sharp take-up bounds clipped to the unit interval. The reported share need
not be assumed valid. Inconsistent data yield an empty set. -/
theorem sharp (ha : 0 ≤ a) (ha' : a < 1) (hb : 0 ≤ b) (hb' : b < 1) (q : K) :
    identifiedSet {m : K × K × K | (0 ≤ m.1 ∧ m.1 ≤ 1) ∧
      (0 ≤ m.2.1 ∧ m.2.1 ≤ a * (1 - m.1)) ∧ (0 ≤ m.2.2 ∧ m.2.2 ≤ b * m.1)}
      (fun m ↦ m.1 + m.2.1 - m.2.2) Prod.fst q =
      {p | max 0 ((q - a) / (1 - a)) ≤ p ∧ p ≤ min 1 (q / (1 - b))} := by
  ext p
  rw [mem_identifiedSet, Set.mem_ofPred_eq, max_le_iff, le_min_iff,
    div_le_iff₀ (sub_pos.mpr ha'), le_div_iff₀ (sub_pos.mpr hb')]
  constructor
  · rintro ⟨⟨r, x, y⟩, ⟨⟨hr, hr'⟩, hx, hy⟩, he, rfl⟩
    obtain ⟨hl, hu⟩ := (feasible ha hb hr hr').mp ⟨x, y, hx, hy, he⟩
    exact ⟨⟨hr, by linarith⟩, hr', by linarith⟩
  · rintro ⟨⟨hp, hl⟩, hp', hu⟩
    obtain ⟨x, y, hx, hy, he⟩ := (feasible (q := q) ha hb hp hp').mpr
      ⟨by linarith, by linarith⟩
    exact ⟨(p, x, y), ⟨⟨hp, hp'⟩, hx, hy⟩, he, rfl⟩

/-- A positive lower bound on take-up requires reported participation above
the false positive cap. -/
theorem positive_floor (ha : a < 1) :
    0 < max 0 ((q - a) / (1 - a)) ↔ a < q := by
  rw [lt_max_iff, lt_div_iff₀ (sub_pos.mpr ha), zero_mul]
  simp

/-- Full coverage is excluded precisely when the unreported share exceeds
the false negative cap. -/
theorem below_full (hb : b < 1) :
    min 1 (q / (1 - b)) < 1 ↔ b < 1 - q := by
  rw [min_lt_iff, div_lt_iff₀ (sub_pos.mpr hb), one_mul]
  simp only [lt_self_iff_false, false_or]
  constructor <;> intro h <;> linarith

end MathEconLib.Identification.Misclassification
