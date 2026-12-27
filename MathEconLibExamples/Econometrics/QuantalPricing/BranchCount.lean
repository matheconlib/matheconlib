/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.QuantalPricing.Symmetry
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Tactic

/-!
# Exactly three low-noise equilibria

The log-odds equation has a derivative whose zeros satisfy a quadratic.
Rolle's theorem therefore rules out four symmetric roots. Combined with
symmetry and the three certified roots, this counts all equilibrium pairs.
-/

@[expose] public section
noncomputable section

namespace MathEconLib.Examples.Econometrics.QuantalPricing.Duopoly

/-- At noise `1 / 100`, the three symmetric equilibria exhaust all equilibrium pairs. -/
theorem exactly_three_low_noise_pairs : ∃ x y z : ℝ, x < y ∧ y < z ∧
    ∀ u v, IsQREPair (1 / 100) u v ↔ u = v ∧ (u = x ∨ u = y ∨ u = z) := by
  let f : ℝ → ℝ := fun t ↦ Real.log (1 - t) - Real.log t - (200 / 63 - 80 / 9 * t)
  have hroot {t : ℝ} (ht : IsQREPair (1 / 100) t t) : f t = 0 := by
    have he := ht.2.2.1
    rw [highResponse_eq_logistic] at he
    have hi : (lowProfit t - highProfit t) / (1 / 100) = 200 / 63 - 80 / 9 * t := by
      unfold lowProfit highProfit
      ring
    rw [hi] at he
    have hm := (eq_div_iff (by positivity)).mp he
    have he' : Real.exp (200 / 63 - 80 / 9 * t) = (1 - t) / t := by
      apply (eq_div_iff ht.1.1.ne').mpr
      nlinarith
    have hl := congrArg Real.log he'
    rw [Real.log_exp, Real.log_div (by linarith [ht.1.2]) ht.1.1.ne'] at hl
    dsimp [f]
    linarith
  have hd (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
      HasDerivAt f (-1 / (1 - t) - 1 / t + 80 / 9) t := by
    convert (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log
      (by change 1 - t ≠ 0; linarith [ht.2])).sub ((hasDerivAt_id t).log ht.1.ne') |>.sub
      ((hasDerivAt_const t (200 / 63 : ℝ)).sub ((hasDerivAt_id t).const_mul (80 / 9)))
      using 1 <;> (try funext s) <;> dsimp [f]
    ring
  have hrolle {a b : ℝ} (hab : a < b)
      (ha : IsQREPair (1 / 100) a a) (hb : IsQREPair (1 / 100) b b) :
      ∃ t ∈ Set.Ioo a b, 80 * t * (1 - t) = 9 := by
    have hinside : Set.Icc a b ⊆ Set.Ioo (0 : ℝ) 1 :=
      fun t ht ↦ ⟨ha.1.1.trans_le ht.1, ht.2.trans_lt hb.1.2⟩
    obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_zero hab
      (fun t ht ↦ (hd t (hinside ht)).continuousAt.continuousWithinAt)
      ((hroot ha).trans (hroot hb).symm)
      (fun t ht ↦ hd t (hinside ⟨ht.1.le, ht.2.le⟩))
    have ht' := hinside ⟨ht.1.le, ht.2.le⟩
    field_simp [ht'.1.ne', show 1 - t ≠ 0 by linarith [ht'.2]] at he
    exact ⟨t, ht, by nlinarith [he]⟩
  have hfour {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
      (ha : IsQREPair (1 / 100) a a) (hb : IsQREPair (1 / 100) b b)
      (hc : IsQREPair (1 / 100) c c) (hdd : IsQREPair (1 / 100) d d) : False := by
    obtain ⟨s, hs, hqs⟩ := hrolle hab ha hb
    obtain ⟨t, ht, hqt⟩ := hrolle hbc hb hc
    obtain ⟨w, hw, hqw⟩ := hrolle hcd hc hdd
    have hst : s < t := hs.2.trans ht.1
    have htw : t < w := ht.2.trans hw.1
    have hp : (s - t) * (s + t - 1) = 0 := by nlinarith [hqs, hqt]
    have hq : (t - w) * (t + w - 1) = 0 := by nlinarith [hqt, hqw]
    have h₁ := (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hst.ne)
    have h₂ := (mul_eq_zero.mp hq).resolve_left (sub_ne_zero.mpr htw.ne)
    linarith
  obtain ⟨x, y, z, hxy, hyz, hx, hy, hz⟩ := three_low_noise_pairs
  refine ⟨x, y, z, hxy, hyz, fun u v ↦ ?_⟩
  constructor
  · intro huv
    have huv' := qre_pair_symmetric (by norm_num : (0 : ℝ) < 1 / 100) huv
    refine ⟨huv', ?_⟩
    subst v
    rcases lt_trichotomy u x with hux | rfl | hxu
    · exact (hfour hux hxy hyz huv hx hy hz).elim
    · exact Or.inl rfl
    rcases lt_trichotomy u y with huy | rfl | hyu
    · exact (hfour hxu huy hyz hx huv hy hz).elim
    · exact Or.inr (Or.inl rfl)
    rcases lt_trichotomy u z with huz | rfl | hzu
    · exact (hfour hxy hyu huz hx hy huv hz).elim
    · exact Or.inr (Or.inr rfl)
    · exact (hfour hxy hyz hzu hx hy hz huv).elim
  · rintro ⟨rfl, rfl | rfl | rfl⟩
    · exact hx
    · exact hy
    · exact hz

end MathEconLib.Examples.Econometrics.QuantalPricing.Duopoly
