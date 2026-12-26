/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Choice.RationalInattention.Basic

/-!
# Gibbs inequality on a possibly strict support

Only actions assigned positive mass by the first distribution need positive reference mass.
The Gibbs identity measures the loss relative to the exponential tilt.
-/

@[expose] public section

noncomputable section
open MathEconLib.Probability
namespace MathEconLib.Choice.RI

variable {J : Type*} [Fintype J]

/-- Every action used by the first lottery has positive mass under the second. -/
def Dominated (p m : FinDist J) : Prop :=
  ∀ j, 0 < p.pmf j → 0 < m.pmf j

private theorem term_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 < a → 0 < b) :
    0 ≤ a * (Real.log a - Real.log b) - a + b := by
  rcases ha.eq_or_lt with h | ha
  · subst a
    simpa using hb
  · have hp := hd ha
    have h := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hp ha)) ha.le
    rw [Real.log_div hp.ne' ha.ne'] at h
    have he : a * (b / a - 1) = b - a := by field_simp
    rw [he] at h
    nlinarith

private theorem term_eq_zero_iff {a b : ℝ} (ha : 0 ≤ a) (hd : 0 < a → 0 < b) :
    a * (Real.log a - Real.log b) - a + b = 0 ↔ a = b := by
  constructor
  · intro hz
    rcases ha.eq_or_lt with h | ha
    · subst a
      simpa using hz.symm
    · by_contra hn
      have hp := hd ha
      have hn' : b / a ≠ 1 := by
        intro h
        exact hn ((div_eq_one_iff_eq ha.ne').mp h).symm
      have h := mul_lt_mul_of_pos_left
        (Real.log_lt_sub_one_of_pos (div_pos hp ha) hn') ha
      rw [Real.log_div hp.ne' ha.ne'] at h
      have he : a * (b / a - 1) = b - a := by field_simp
      rw [he] at h
      nlinarith
  · rintro rfl
    ring

private theorem kl_eq_sum (p m : FinDist J) :
    kl p m = ∑ j, (p.pmf j * (Real.log (p.pmf j) - Real.log (m.pmf j))
      - p.pmf j + m.pmf j) := by
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, p.sum_one, m.sum_one]
  unfold kl
  ring

/-- Relative entropy is nonnegative on dominated pairs, including boundary lotteries. -/
theorem kl_nonneg_of_dom (p m : FinDist J) (hd : Dominated p m) : 0 ≤ kl p m := by
  rw [kl_eq_sum]
  exact Finset.sum_nonneg fun j _ ↦ term_nonneg (p.nonneg j) (m.nonneg j) (hd j)

/-- Under support domination, relative entropy vanishes exactly for equal lotteries. -/
theorem kl_zero_iff_of_dom (p m : FinDist J) (hd : Dominated p m) :
    kl p m = 0 ↔ p = m := by
  constructor
  · intro h
    rw [kl_eq_sum] at h
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j (_ : j ∈ Finset.univ) ↦ term_nonneg (p.nonneg j) (m.nonneg j) (hd j))).mp h
    apply FinDist.ext
    intro j
    exact (term_eq_zero_iff (p.nonneg j) (hd j)).mp (hzero j (Finset.mem_univ j))
  · rintro rfl
    simp [kl]

/-- Exponential tilting never adds an action to the support. -/
theorem tilt_dom (m : FinDist J) (v : J → ℝ) : Dominated (tilt m v) m := by
  intro j hj
  by_contra h
  have hz : m.pmf j = 0 := le_antisymm (le_of_not_gt h) (m.nonneg j)
  change 0 < m.pmf j * Real.exp (v j) / partition m v at hj
  rw [hz, zero_mul, zero_div] at hj
  exact (lt_irrefl 0) hj

/-- Tilting the reference preserves domination. -/
theorem dom_tilt (p m : FinDist J) (v : J → ℝ) (hd : Dominated p m) :
    Dominated p (tilt m v) := by
  intro j hj
  exact div_pos (mul_pos (hd j hj) (Real.exp_pos _)) (partition_pos m v)

/-- The payoff loss from using a different lottery equals its divergence from the tilt. -/
theorem gibbs (p m : FinDist J) (v : J → ℝ) (hd : Dominated p m) :
    Real.log (partition m v) - (p.expect v - kl p m) = kl p (tilt m v) := by
  have hterm (j : J) :
      p.pmf j * (Real.log (p.pmf j) - Real.log ((tilt m v).pmf j)) =
      p.pmf j * (Real.log (p.pmf j) - Real.log (m.pmf j)) -
      p.pmf j * v j + p.pmf j * Real.log (partition m v) := by
    rcases (p.nonneg j).eq_or_lt with hz | hp
    · rw [← hz]
      ring
    · have hm := hd j hp
      change p.pmf j * (Real.log (p.pmf j) -
        Real.log (m.pmf j * Real.exp (v j) / partition m v)) = _
      rw [Real.log_div (mul_pos hm (Real.exp_pos _)).ne' (partition_pos m v).ne',
        Real.log_mul hm.ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
  unfold kl
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    p.sum_one, one_mul, FinDist.expect, smul_eq_mul]
  ring

end MathEconLib.Choice.RI
