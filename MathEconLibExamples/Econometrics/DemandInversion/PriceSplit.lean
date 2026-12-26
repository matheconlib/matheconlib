/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A two-point split with a prescribed reciprocal moment
-/

@[expose] public section

namespace MathEconLib.Examples.Econometrics.DemandInversion

private theorem scalar_price_split (z L : ℝ) (hz : 0 < z ∧ z < 1) (hL : 1 < L) :
    ∃ a b w : ℝ, (0 < a ∧ a < 1) ∧ (0 < b ∧ b < 1) ∧
      (0 < w ∧ w < 1) ∧ w * a + (1 - w) * b = z ∧
      w / a + (1 - w) / b = L / z := by
  let b := (1 + z) / 2
  have hzb : z < b := by dsimp [b]; linarith [hz.2]
  have hb : 0 < b := lt_trans hz.1 hzb
  have hb1 : b < 1 := by dsimp [b]; linarith [hz.2]
  have hd : 0 < L * b - z := by nlinarith
  let a := z * (b - z) / (L * b - z)
  have ha : 0 < a := div_pos (mul_pos hz.1 (sub_pos.mpr hzb)) hd
  have haz : a < z := by
    apply (div_lt_iff₀ hd).mpr
    nlinarith [mul_pos hz.1 (mul_pos (sub_pos.mpr hL) hb)]
  have hab : 0 < b - a := by linarith
  let w := (b - z) / (b - a)
  have hw : 0 < w := div_pos (sub_pos.mpr hzb) hab
  have hw1 : w < 1 := by
    apply (div_lt_one hab).mpr
    linarith
  have haeq : a * (L * b - z) = z * (b - z) := by
    dsimp [a]
    exact div_mul_cancel₀ _ (ne_of_gt hd)
  have heq : (a + b - z) * z = L * (a * b) := by nlinarith [haeq]
  refine ⟨a, b, w, ⟨ha, lt_trans haz hz.2⟩, ⟨hb, hb1⟩, ⟨hw, hw1⟩, ?_, ?_⟩
  · dsimp [w]
    field_simp
    ring
  · calc
      w / a + (1 - w) / b = (a + b - z) / (a * b) := by
        dsimp [w]
        field_simp
        ring
      _ = L / z := (div_eq_div_iff (ne_of_gt (mul_pos ha hb)) (ne_of_gt hz.1)).mpr heq

variable {K : Type*} [Fintype K] [Nonempty K]

/-- Split each interior probability into two interior probabilities,
preserving shares and first moments while raising the reciprocal total. -/
theorem price_split (s u : K → ℝ) (B : ℝ) (z : K → ℝ) (x : K → K → ℝ)
    (hz : ∀ i, 0 < z i ∧ z i < 1) (hx : ∀ i k, 0 < x i k)
    (h0 : ∀ k, ∑ i, x i k = s k)
    (h1 : ∀ k, ∑ i, x i k * z i = s k * u k)
    (hg : (∑ i, ∑ k, x i k / z i) < B) :
    ∃ (Z : K × Bool → ℝ) (X : K × Bool → K → ℝ),
      (∀ i, 0 < Z i ∧ Z i < 1) ∧ (∀ i k, 0 < X i k) ∧
      (∀ k, ∑ i, X i k = s k) ∧
      (∀ k, ∑ i, X i k * Z i = s k * u k) ∧
      (∑ i, ∑ k, X i k / Z i) = B := by
  classical
  let A := ∑ i, ∑ k, x i k / z i
  have hA : 0 < A := by
    apply Finset.sum_pos
    · intro i hi
      exact Finset.sum_pos (fun k hk ↦ div_pos (hx i k) (hz i).1) Finset.univ_nonempty
    · exact Finset.univ_nonempty
  have hL : 1 < B / A := (one_lt_div hA).mpr hg
  choose a b w ha hb hw hm hr using fun i ↦ scalar_price_split (z i) (B / A) (hz i) hL
  let Z : K × Bool → ℝ := fun i ↦ if i.2 then b i.1 else a i.1
  let X : K × Bool → K → ℝ := fun i k ↦
    if i.2 then x i.1 k * (1 - w i.1) else x i.1 k * w i.1
  refine ⟨Z, X, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i, t⟩; cases t <;> simp [Z, ha, hb]
  · rintro ⟨i, t⟩ k
    cases t
    · exact mul_pos (hx i k) (hw i).1
    · exact mul_pos (hx i k) (sub_pos.mpr (hw i).2)
  · intro k
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, X, Bool.false_eq_true, ↓reduceIte]
    convert h0 k using 1
    apply Finset.sum_congr rfl
    intro i hi
    ring
  · intro k
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, X, Z, Bool.false_eq_true, ↓reduceIte]
    convert h1 k using 1
    apply Finset.sum_congr rfl
    intro i hi
    calc
      _ = x i k * (w i * a i + (1 - w i) * b i) := by ring
      _ = _ := by rw [hm i]
  · rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, X, Z, Bool.false_eq_true, ↓reduceIte]
    simp only [← Finset.sum_add_distrib]
    have he (i k : K) :
        x i k * (1 - w i) / b i + x i k * w i / a i =
          (B / A) * (x i k / z i) := by
      calc
        _ = x i k * (w i / a i + (1 - w i) / b i) := by ring
        _ = _ := by rw [hr i]; ring
    simp_rw [he]
    simp_rw [← Finset.mul_sum]
    exact div_mul_cancel₀ B (ne_of_gt hA)

end MathEconLib.Examples.Econometrics.DemandInversion
