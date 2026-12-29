/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import MathEconLibExamples.PoliticalEconomy.Comparisons
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Targeted transfers and the political return to a false warning

Write x for the pro-redistribution candidate's extra poll tax on the out-group,
divided by the difference in general tax rates. Each unit of x shifts the ordinary
voter cutoff up by the population ratio ρ = p/(1−p). A believer also takes account
of the smaller transfer to the out-group. The resulting difference of income CDFs
determines the return to fabrication.

Edward L. Glaeser (2005), *The Political Economy of Hatred*, QJE 120(1), 45–86,
[DOI: 10.1162/0033553053327434](https://doi.org/10.1162/0033553053327434).
Section III.B, Proposition 4 of the author's October 26, 2004 draft.
-/

@[expose] public section
noncomputable section

open MathEconLib MathEconLib.ValueDistribution Set

namespace MathEconLibExamples.Hatred.Election

variable (e : Election)

/-- The two shifts induced by the targeted transfer. The mean field now represents
the ordinary income cutoff, while the base is the remaining net transfer difference. -/
def targeted (ρ x : ℝ) : Election :=
  { e with mean := e.mean + ρ * x, base := e.base - x }

/-- The exact local effect of the policy on the mass of switchers. -/
theorem switching_deriv (ρ f x upper lower : ℝ)
    (hu : HasDerivAt (e.income.probBelow) upper ((e.targeted ρ x).mean))
    (hl : HasDerivAt (e.income.probBelow) lower ((e.targeted ρ x).threshold f)) :
    HasDerivAt (fun t ↦ e.income.probBelow (e.targeted ρ t).mean -
      e.income.probBelow ((e.targeted ρ t).threshold f))
      (upper * ρ - lower * (ρ + posterior e.q f * e.damage)) x := by
  have h₁ : HasDerivAt (fun t ↦ e.mean + ρ * t) ρ x := by
    simpa using ((hasDerivAt_id' x).const_mul ρ).const_add e.mean
  have h₂ : HasDerivAt (fun t ↦ (e.targeted ρ t).threshold f)
      (ρ + posterior e.q f * e.damage) x := by
    simpa [threshold, targeted] using! h₁.sub
      (((hasDerivAt_id' x).const_sub e.base).const_mul (posterior e.q f * e.damage))
  exact (hu.comp x h₁).sub (hl.comp x h₂)

/-- Proposition 4 as a finite comparison. Impose the paper's sufficient density
inequality along the policy interval at the old equilibrium belief. Moving x down
raises the expenditure cutoff even after voters revise that belief. The price of
campaign funds is held fixed throughout. -/
theorem targeted_cutoff_lt {ρ x y f g : ℝ} (hρ : 0 ≤ ρ) (hxy : x < y)
    (hx : (e.targeted ρ x).Regular)
    (hf : (e.targeted ρ y).Equilibrium f) (hg : (e.targeted ρ x).Equilibrium g)
    (hw : 0 < e.weight * e.accepts f)
    (hd : ∀ t ∈ Icc x y, ∃ upper lower : ℝ,
      HasDerivAt (e.income.probBelow) upper (e.targeted ρ t).mean ∧
      HasDerivAt (e.income.probBelow) lower ((e.targeted ρ t).threshold f) ∧
      0 ≤ lower ∧ upper * ρ < lower * (posterior e.q f * e.damage)) :
    (e.targeted ρ y).cutoff f < (e.targeted ρ x).cutoff g := by
  let S := fun t ↦ e.income.probBelow (e.targeted ρ t).mean -
    e.income.probBelow ((e.targeted ρ t).threshold f)
  have hs : StrictAntiOn S (Icc x y) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc x y)
    · intro t ht
      obtain ⟨u, l, hu, hl, _⟩ := hd t ht
      exact (e.switching_deriv ρ f t u l hu hl).continuousAt.continuousWithinAt
    · intro t ht
      obtain ⟨u, l, hu, hl, hl₀, h⟩ := hd t (interior_subset ht)
      unfold S
      rw [(e.switching_deriv ρ f t u l hu hl).deriv]
      nlinarith [mul_nonneg hl₀ hρ]
  exact cutoff_lt_of_lt hx hf hg rfl (div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left (hs (left_mem_Icc.mpr hxy.le) (right_mem_Icc.mpr hxy.le) hxy) hw)
    hx.funds)

end MathEconLibExamples.Hatred.Election
