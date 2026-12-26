/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Positive origin and destination factors, margins and gravity tests -/

@[expose] public section

namespace MathEconLib.Examples.Trade

variable {I J : Type*}

/-- The flow table is a kernel scaled by positive origin and destination factors. -/
def Gravity (X K : I → J → ℝ) : Prop :=
  ∃ (u : I → ℝ) (v : J → ℝ), (∀ i, 0 < u i) ∧ (∀ j, 0 < v j) ∧
    ∀ i j, X i j = u i * v j * K i j

private theorem log_weight_nonneg {a b k : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hk : 0 ≤ k) : 0 ≤ (a * k - b * k) * (Real.log a - Real.log b) := by
  rcases le_total a b with h | h
  · have hl := Real.strictMonoOn_log.monotoneOn ha hb h
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (mul_le_mul_of_nonneg_right h hk))
      (sub_nonpos.mpr hl)
  · have hl := Real.strictMonoOn_log.monotoneOn hb ha h
    exact mul_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_right h hk))
      (sub_nonneg.mpr hl)

private theorem eq_of_log_weight_zero {a b k : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : (a * k - b * k) * (Real.log a - Real.log b) = 0) : a * k = b * k := by
  rcases mul_eq_zero.mp h with h | h
  · exact sub_eq_zero.mp h
  · have hab := Real.strictMonoOn_log.injOn ha hb (sub_eq_zero.mp h)
    rw [hab]

/-- Row and column margins uniquely determine flows for a fixed nonnegative kernel.
The factors themselves need not be unique, and structural zeros are permitted. -/
theorem Gravity.unique {X Y K : I → J → ℝ} [Fintype I] [Fintype J]
    (hx : Gravity X K) (hy : Gravity Y K) (hk : ∀ i j, 0 ≤ K i j)
    (hr : ∀ i, (∑ j, X i j) = ∑ j, Y i j)
    (hc : ∀ j, (∑ i, X i j) = ∑ i, Y i j) : X = Y := by
  classical
  obtain ⟨u, v, hu, hv, hx⟩ := hx
  obtain ⟨u', v', hu', hv', hy⟩ := hy
  let A := fun i => Real.log (u i) - Real.log (u' i)
  let B := fun j => Real.log (v j) - Real.log (v' j)
  have hlog (i : I) (j : J) : A i + B j =
      Real.log (u i * v j) - Real.log (u' i * v' j) := by
    rw [Real.log_mul (ne_of_gt (hu i)) (ne_of_gt (hv j)),
      Real.log_mul (ne_of_gt (hu' i)) (ne_of_gt (hv' j))]
    dsimp [A, B]
    ring
  have hn (i : I) (j : J) : 0 ≤ (X i j - Y i j) * (A i + B j) := by
    rw [hx, hy, hlog]
    exact log_weight_nonneg (mul_pos (hu i) (hv j)) (mul_pos (hu' i) (hv' j)) (hk i j)
  have hs : (∑ i, ∑ j, (X i j - Y i j) * (A i + B j)) = 0 := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    have hrow : (∑ i, ∑ j, (X i j - Y i j) * A i) = 0 := by
      simp_rw [← Finset.sum_mul, Finset.sum_sub_distrib, hr, sub_self, zero_mul]
      simp
    have hcol : (∑ i, ∑ j, (X i j - Y i j) * B j) = 0 := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, Finset.sum_sub_distrib, hc, sub_self, zero_mul]
      simp
    rw [hrow, hcol, add_zero]
  have hz (i : I) (j : J) : (X i j - Y i j) * (A i + B j) = 0 := by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      Finset.sum_nonneg (fun j _ => hn i j))).mp hs i (Finset.mem_univ i)
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn i j)).mp hi j (Finset.mem_univ j)
  funext i j
  have h := hz i j
  rw [hx, hy, hlog] at h
  rw [hx, hy]
  exact eq_of_log_weight_zero (mul_pos (hu i) (hv j)) (mul_pos (hu' i) (hv' j)) h

/-- Division-free tetrad restriction, valid even at structural zeros. -/
theorem Gravity.tetrad {X K : I → J → ℝ} (hx : Gravity X K)
    (i i' : I) (j j' : J) :
    X i j * X i' j' * K i j' * K i' j =
      X i j' * X i' j * K i j * K i' j' := by
  obtain ⟨u, v, _, _, hx⟩ := hx
  simp_rw [hx]
  ring

/-- For positive flows and a positive kernel, tetrads suffice for gravity.
A reference origin and destination fix the arbitrary normalization. -/
theorem gravity_of_tetrad_pos {X K : I → J → ℝ}
    (hX : ∀ i j, 0 < X i j) (hK : ∀ i j, 0 < K i j)
    (i₀ : I) (j₀ : J)
    (ht : ∀ i i' j j', X i j * X i' j' * K i j' * K i' j =
      X i j' * X i' j * K i j * K i' j') : Gravity X K := by
  refine ⟨fun i => X i j₀ / K i j₀,
    fun j => (X i₀ j / K i₀ j) / (X i₀ j₀ / K i₀ j₀),
    fun i => div_pos (hX i j₀) (hK i j₀),
    fun j => div_pos (div_pos (hX i₀ j) (hK i₀ j))
      (div_pos (hX i₀ j₀) (hK i₀ j₀)), ?_⟩
  intro i j
  have h := ht i i₀ j j₀
  field_simp [ne_of_gt (hK i j₀), ne_of_gt (hK i₀ j),
    ne_of_gt (hK i₀ j₀), ne_of_gt (hX i₀ j₀)]
  nlinarith [h]

end MathEconLib.Examples.Trade
