/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.RevealedPreference.Afriat
public import Mathlib.Tactic.FinCases

/-!
# Counterfactual welfare nonidentification

Even all income observations at a fixed price may leave welfare comparisons
undetermined. On a two-good menu with equal unit prices and all expenditures
on the first good, every linear utility with first-good weight greater than
one has the same unique demand at each observed income. A pair of bundles
trading higher first-good consumption against lower total expenditure can
nevertheless be ranked in opposite orders by two regular rationalizers.

The conclusion concerns ordinal comparisons within a single consumer, not
interpersonal cardinal utility. It complements Afriat's existence theorem.
-/

@[expose] public section

set_option autoImplicit false

namespace MathEconLib.RevealedPreference

variable {T : Type*}

/-- Every positive linear price vector is a regular utility. -/
theorem dot_utility_regular (p : Bundle 2) (hp : ∀ i, 0 < p i) :
    Continuous (dot p) ∧ ConcaveOn ℝ Set.univ (dot p) ∧
      StrictlyIncreasing (dot p) := by
  refine ⟨continuous_dot p, ⟨convex_univ, ?_⟩, ?_⟩
  · intro x _hx y _hy a b _ha _hb _hab
    rw [dot_add_smul]
    simp only [smul_eq_mul]
    exact le_rfl
  · intro x y hxy
    exact dot_strictlyIncreasing_of_pos hp hxy

/-- At fixed equal prices, a regular linear utility strictly preferring the
first good per unit has unique corner demand at every income. -/
theorem first_good_corner_strict (D : Dataset 2 T)
    (hp : ∀ t, D.price t = ![1, 1]) (hq : ∀ t, D.choice t 1 = 0)
    {c : ℝ} (hc : 1 < c) (t : T) (y : Bundle 2)
    (hy : Affordable D t y) (hne : y ≠ D.choice t) :
    dot ![c, 1] y < dot ![c, 1] (D.choice t) := by
  have hb : y 0 + y 1 ≤ D.choice t 0 := by
    have h := hy.2
    simpa [expenditure, hp t, dot, dotProduct, Fin.sum_univ_two, hq t] using h
  have hy1 : 0 ≤ y 1 := hy.1 1
  have hy0 : y 0 ≤ D.choice t 0 := by linarith
  have hlt : y 0 < D.choice t 0 := by
    refine lt_of_le_of_ne hy0 ?_
    intro h
    have h1 : y 1 = 0 := by linarith
    apply hne
    funext i
    fin_cases i
    · simpa using h
    · simpa [hq t] using h1
  have hprod : 0 < (c - 1) * (D.choice t 0 - y 0) :=
    mul_pos (by linarith) (sub_pos.mpr hlt)
  simp [dot, dotProduct, Fin.sum_univ_two, hq t]
  nlinarith only [hb, hprod]

/-- The same corner data are rationalized by every positive linear utility
with first-good weight strictly above one. -/
theorem first_good_corner_rationalizes (D : Dataset 2 T)
    (hp : ∀ t, D.price t = ![1, 1]) (hq : ∀ t, D.choice t 1 = 0)
    {c : ℝ} (hc : 1 < c) :
    UtilityRationalizes D (dot ![c, 1]) := by
  intro t y hy
  by_cases h : y = D.choice t
  · rw [h]
  · exact (first_good_corner_strict D hp hq hc t y hy h).le

/-- If the first bundle contains more of good zero, the expenditure gap per
extra unit gives the exact switch point within the linear family. The
threshold exceeds one precisely when the first bundle costs less at unit
prices, so only then can a weight above one strictly favor the second. -/
theorem corner_weight_threshold (x y : Bundle 2) (hfirst : y 0 < x 0) (c : ℝ) :
    dot ![c, 1] x < dot ![c, 1] y ↔
      c < 1 + (y 0 + y 1 - (x 0 + x 1)) / (x 0 - y 0) := by
  rw [← sub_lt_iff_lt_add', lt_div_iff₀ (sub_pos.mpr hfirst)]
  simp only [dot, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_mul]
  constructor <;> intro h <;> linarith

/-- A positive first-good difference and negative total-expenditure difference
suffice for opposite strict rankings by regular, observationally equivalent
linear utilities. No finiteness assumption on the observation index is needed. -/
theorem corner_welfare_ranking_reversal (D : Dataset 2 T)
    (hp : ∀ t, D.price t = ![1, 1]) (hq : ∀ t, D.choice t 1 = 0)
    (x y : Bundle 2) (hfirst : y 0 < x 0)
    (htotal : x 0 + x 1 < y 0 + y 1) :
    ∃ u v : Utility 2,
      (Continuous u ∧ ConcaveOn ℝ Set.univ u ∧ StrictlyIncreasing u ∧
        UtilityRationalizes D u) ∧
      (Continuous v ∧ ConcaveOn ℝ Set.univ v ∧ StrictlyIncreasing v ∧
        UtilityRationalizes D v) ∧ u x < u y ∧ v y < v x := by
  let a : ℝ := x 0 - y 0
  let d : ℝ := y 0 + y 1 - (x 0 + x 1)
  have ha : 0 < a := sub_pos.mpr hfirst
  have hd : 0 < d := sub_pos.mpr htotal
  let k : ℝ := d / a
  have hk : 0 < k := div_pos hd ha
  have hka : k * a = d := div_mul_cancel₀ d ha.ne'
  let c : ℝ := 1 + k / 2
  let e : ℝ := 1 + 2 * k
  have hc : 1 < c := by dsimp [c]; linarith
  have he : 1 < e := by dsimp [e]; linarith
  have hcp : ∀ i : Fin 2, 0 < (![c, 1] : Bundle 2) i := by
    intro i
    fin_cases i
    · simpa using (lt_trans zero_lt_one hc)
    · norm_num
  have hep : ∀ i : Fin 2, 0 < (![e, 1] : Bundle 2) i := by
    intro i
    fin_cases i
    · simpa using (lt_trans zero_lt_one he)
    · norm_num
  obtain ⟨hu, huc, hum⟩ := dot_utility_regular _ hcp
  obtain ⟨hv, hvc, hvm⟩ := dot_utility_regular _ hep
  refine ⟨dot ![c, 1], dot ![e, 1],
    ⟨hu, huc, hum, first_good_corner_rationalizes D hp hq hc⟩,
    ⟨hv, hvc, hvm, first_good_corner_rationalizes D hp hq he⟩, ?_, ?_⟩
  · apply (corner_weight_threshold x y hfirst c).mpr
    change 1 + k / 2 < 1 + k
    linarith
  · simp [dot, dotProduct, Fin.sum_univ_two, e]
    dsimp [a, d] at hka hd
    nlinarith only [hka, hd]

end MathEconLib.RevealedPreference
