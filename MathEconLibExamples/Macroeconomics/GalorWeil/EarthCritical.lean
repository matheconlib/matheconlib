/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.EarthLeakage
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A geometrically declining proportional gap cannot protect a finite reserve

A positive use path whose proportional losses are at most `C * δ^t`, with
`0 ≤ δ < 1`, has a strictly positive lower bound after a finite date. Its
cumulative use therefore exceeds every finite reserve. No upper growth bound
or monotonicity of the use path is assumed.
-/

@[expose] public section
noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Earth

/-- Once the remaining proportional losses are sufficiently small, a positive
half of the stock at that date is a permanent lower bound. -/
theorem declining_gap_tail_lower {x : ℕ → ℝ} {C δ : ℝ}
    (hx : ∀ t, 0 < x t) (hC : 0 ≤ C) (hd : 0 ≤ δ) (hd1 : δ < 1)
    (hstep : ∀ t, (1 - C * δ ^ t) * x t ≤ x (t + 1))
    (J : ℕ) (hJ : C * δ ^ J ≤ (1 - δ) / 2) (n : ℕ) :
    x J * (1 / 2 + δ ^ n / 2) ≤ x (J + n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hp0 : 0 ≤ δ ^ n := pow_nonneg hd n
    have hp1 : δ ^ n ≤ 1 := pow_le_one₀ hd hd1.le
    have ha0 : 0 ≤ C * δ ^ J := mul_nonneg hC (pow_nonneg hd J)
    have hap := mul_le_mul_of_nonneg_left hp1 ha0
    have hcoef : 0 ≤ 1 - C * δ ^ J * δ ^ n := by nlinarith
    have hsmall : C * δ ^ J * (1 / 2 + δ ^ n / 2) ≤ (1 - δ) / 2 := by
      nlinarith [mul_nonneg ha0 (sub_nonneg.mpr hp1)]
    have hprod := mul_le_mul_of_nonneg_left hsmall (mul_nonneg (hx J).le hp0)
    have hm := mul_le_mul_of_nonneg_left ih hcoef
    have hs := hstep (J + n)
    rw [pow_add] at hs
    rw [Nat.add_assoc] at hs
    rw [pow_succ]
    nlinarith

theorem declining_gap_exhausts {x : ℕ → ℝ} {C δ : ℝ}
    (hx : ∀ t, 0 < x t) (hC : 0 ≤ C) (hd : 0 ≤ δ) (hd1 : δ < 1)
    (hstep : ∀ t, (1 - C * δ ^ t) * x t ≤ x (t + 1)) (W : ℝ) :
    ∃ T : ℕ, W < ∑ t ∈ Finset.range T, x t := by
  have hJexists : ∃ J : ℕ, C * δ ^ J ≤ (1 - δ) / 2 := by
    by_cases hzero : C = 0
    · exact ⟨0, by rw [hzero]; nlinarith⟩
    · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hzero)
      have heps : 0 < ((1 - δ) / 2) / C := div_pos (by linarith) hCpos
      obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one heps hd1
      refine ⟨J, ?_⟩
      have hm := (lt_div_iff₀ hCpos).mp hJ
      nlinarith
  obtain ⟨J, hJ⟩ := hJexists
  have hfloor : ∀ n : ℕ, x J / 2 ≤ x (J + n) := by
    intro n
    have hl := declining_gap_tail_lower hx hC hd hd1 hstep J hJ n
    have hp := mul_nonneg (hx J).le (pow_nonneg hd n)
    nlinarith
  obtain ⟨N, hN⟩ := finite_budget_exceeded (S := W)
    (show 0 < x J / 2 from div_pos (hx J) (by norm_num)) hfloor
  refine ⟨J + N, ?_⟩
  have hprefix : 0 ≤ ∑ t ∈ Finset.range J, x t :=
    Finset.sum_nonneg (fun t _ => (hx t).le)
  rw [Finset.sum_range_add]
  linarith

end MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Earth
end
