/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.ReturnScale
public import MathEconLibExamples.Macroeconomics.GalorWeil.ReturnSteady
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Schooling roots and technology effects

For the constructed economy, reduce the positive fixed points at the starting
population to a quadratic. Verify the A4 inequalities at the greatest root at that
population. This calculation makes no assumption that scale stays fixed later.

## References

Oded Galor and David N. Weil (2000), *Population, Technology, and Growth: From Malthusian
Stagnation to the Demographic Transition and Beyond*, American Economic Review **90**(4),
806–828. [DOI: 10.1257/aer.90.4.806](https://doi.org/10.1257/aer.90.4.806).
-/

@[expose] public section

noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.Historical
open Set

private lemma positive_fixed_equation {g e : ℝ} (he : 0 < e)
    (hf : max 0 ((g - 1) / (g + 3)) = e) : (g - 1) / (g + 3) = e := by
  by_cases h : 0 ≤ (g - 1) / (g + 3)
  · simpa [max_eq_right h] using hf
  · have hh : e = 0 := by simpa [max_eq_left (le_of_not_ge h)] using hf.symm
    linarith

/-- The positive fixed points at the historical initial population satisfy a quadratic. -/
theorem positive_fixed_polynomial {e : ℝ} (he : 0 < e) :
    Return.E (G e (41 / 100)) = e ↔ 31341 * e ^ 2 - 26258 * e + 445 = 0 := by
  have hd : 0 < 1 + e := by positivity
  have hg : 0 < G e (41 / 100) + 3 := by unfold G; positivity
  have hrepr : G e (41 / 100) = 246 / 691 + 42 * e / (1 + e) := by
    unfold G
    norm_num
  constructor
  · intro hf
    have h := positive_fixed_equation he hf
    have h' := (div_eq_iff hg.ne').mp h
    rw [hrepr] at h'
    field_simp at h'
    nlinarith [h']
  · intro hp
    have h : (G e (41 / 100) - 1) / (G e (41 / 100) + 3) = e := by
      apply (div_eq_iff hg.ne').2
      rw [hrepr]
      field_simp
      nlinarith [hp]
    change max 0 _ = e
    rw [h, max_eq_right he.le]

/-- The high fixed point is unique. Lower fixed points are allowed. -/
theorem high_fixed_unique {e f : ℝ} (he : 3 / 4 < e) (hf : 3 / 4 < f)
    (heq : Return.E (G e (41 / 100)) = e)
    (hfq : Return.E (G f (41 / 100)) = f) : e = f := by
  have hpe := (positive_fixed_polynomial (by linarith : 0 < e)).mp heq
  have hpf := (positive_fixed_polynomial (by linarith : 0 < f)).mp hfq
  have hmul : (e - f) * (31341 * (e + f) - 26258) = 0 := by nlinarith
  rcases mul_eq_zero.mp hmul with h | h
  · linarith
  · linarith

/-- A4 at the historical initial scale, with the greatest nonnegative fixed point. -/
theorem greatest_high_root_A4 :
    ∃ eH : ℝ, 3 / 4 < eH ∧ P.E (P.innov eH (41 / 100)) = eH ∧
      (∀ e : ℝ, 0 ≤ e → P.E (P.innov e (41 / 100)) = e → e ≤ eH) ∧
      (1 : ℝ) < P.γ / P.q - 1 ∧ P.γ / P.q - 1 < P.innov eH (41 / 100) := by
  have hc : ContinuousOn (fun e : ℝ => 31341 * e ^ 2 - 26258 * e + 445) (Icc (3 / 4) 1) := by
    fun_prop
  obtain ⟨e, he, hp⟩ := intermediate_value_Icc (by norm_num : (3 / 4:ℝ) ≤ 1) hc
    (show (0 : ℝ) ∈ Icc (31341 * (3 / 4) ^ 2 - 26258 * (3 / 4) + 445)
      (31341 * 1 ^ 2 - 26258 * 1 + 445) by norm_num)
  have hep : 0 < e := by linarith [he.1]
  have hb : 3 / 4 < e := by
    have hne : e ≠ 3 / 4 := by intro hh; rw [hh] at hp; norm_num at hp
    exact lt_of_le_of_ne he.1 (Ne.symm hne)
  have hf := (positive_fixed_polynomial hep).mpr hp
  refine ⟨e, hb, hf, ?_, ?_, ?_⟩
  · intro f _ hfq
    by_cases hlow : f ≤ 3 / 4
    · linarith
    · exact (high_fixed_unique (lt_of_not_ge hlow) hb hfq hf).le
  · norm_num [P]
  · have hfrac : 3 / 7 < e / (1 + e) := (lt_div_iff₀ (by positivity)).2 (by linarith)
    change (3 / 4:ℝ) / (453 / 10000) - 1 < G e (41 / 100)
    unfold G
    norm_num
    rw [mul_div_assoc]
    linarith

/-- Zero is also a fixed point at the initial population. -/
theorem zero_fixed : P.E (P.innov 0 (41 / 100)) = 0 := by
  norm_num [P, G, Return.E]

/-- The household first-order condition is strictly negative at the origin. -/
theorem A1 :
    Parent.educationFOC P.h Parent.humanCapitalE P.q P.u 0 0 < 0 := by
  norm_num [P, Return.H, Parent.educationFOC, Parent.humanCapitalE]

/-- The actual schooling derivatives have the signs required by A2. -/
theorem A2 {g : ℝ} (hg : 1 < g) :
    HasDerivAt P.E (4 / (g + 3) ^ 2) g ∧
    HasDerivAt (deriv P.E) (-8 / (g + 3) ^ 3) g ∧
    0 < 4 / (g + 3) ^ 2 ∧ -8 / (g + 3) ^ 3 < 0 := by
  exact ⟨Parent.schooling_deriv hg, Parent.schooling_deriv_two hg,
    Parent.schooling_branch_derivative_signs hg⟩

theorem school_cutoff : SchoolCutoff P 1 := by
  intro g hg
  exact Parent.schooling_zero_iff hg

/-- The income effect of technology growth holds education, population, and
previous technology per current worker K fixed. Thus current resources are
K * (1 + g). This derivative is not a derivative along the endogenous path. -/
theorem income_growth_deriv {e g K : ℝ} (he : 0 ≤ e) (hg : 0 ≤ g)
    (hK : 0 < K) (L : ℝ) :
    HasDerivAt (fun t : ℝ => z P ⟨e, t, K * (1 + t), L⟩)
      (K * (1 - (g + 1) * (g + 5) / ((g + 3) ^ 2 * (1 + e))) /
        (2 * Real.sqrt (K * (Return.H e g * (1 + g))))) g := by
  have hh : 0 < Return.H e g := Return.hpos he hg
  have hp : 0 < K * (Return.H e g * (1 + g)) := by positivity
  have hd := (Parent.effective_capital_deriv (C:=1) he hg).const_mul K
  have hs := hd.sqrt hp.ne'
  have hcont : ContinuousAt (Return.H e) g :=
    (Parent.humanCapital_deriv_g 1 he hg).continuousAt
  have hnear : ∀ᶠ t in nhds g, 0 < Return.H e t :=
    hcont.eventually (eventually_gt_nhds hh)
  apply hs.congr_of_eventuallyEq
  filter_upwards [hnear] with t ht
  change (Return.H e t) ^ (1 / 2:ℝ) * (K * (1 + t)) ^ (1 - 1 / 2:ℝ) = _
  rw [show (1 - 1 / 2:ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_mul ht.le]
  congr 1
  change Return.H e t * (K * (1 + t)) = K * (Return.H e t * (1 + t))
  ring

/-- The p.813 positive income effect for this witness, stated directly for z.
Population L is held fixed; its value does not enter this partial derivative. -/
theorem income_growth_deriv_positive {e g K : ℝ} (he : 0 ≤ e) (hg : 0 ≤ g)
    (hK : 0 < K) (L : ℝ) :
    0 < deriv (fun t : ℝ => z P ⟨e, t, K * (1 + t), L⟩) g := by
  rw [(income_growth_deriv he hg hK L).deriv]
  have hh : 0 < Return.H e g := Return.hpos he hg
  have hp := Parent.effective_capital_deriv_positive (C:=1) (by norm_num) he hg
  exact div_pos (mul_pos hK hp) (mul_pos (by norm_num) (Real.sqrt_pos.2 (by positivity)))

end MathEconLibExamples.Macroeconomics.GalorWeil.Historical
end
