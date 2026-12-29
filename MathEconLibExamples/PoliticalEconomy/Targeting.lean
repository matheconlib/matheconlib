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
import Mathlib.Tactic.FieldSimp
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

/-- The two shifts induced by the targeted transfer. The reduced form stores
voting cutoffs separately from demographic means. Only the in-group vote gain
enters the baseline expenditure cutoff. The out-group vote cancels. -/
def targeted (ρ x : ℝ) : Election :=
  { e with ordinary := e.ordinary + ρ * x, base := e.base - x }

/-- Raising the general tax by T and the out-group poll tax by C changes the
ordinary payoff by T times the pretax gap plus the per capita poll tax transfer.
The out-group gets T times the original base less C. -/
theorem targeted_vote_iff (T C p f y : ℝ) (hT : 0 < T) (hp : p < 1) :
    0 < T * (e.ordinary - y) + p * C / (1 - p) -
      posterior e.q f * e.damage * (T * e.base - C) ↔
      y < (e.targeted (p / (1 - p)) (C / T)).threshold f := by
  rw [show T * (e.ordinary - y) + p * C / (1 - p) -
      posterior e.q f * e.damage * (T * e.base - C) =
      T * ((e.targeted (p / (1 - p)) (C / T)).threshold f - y) by
        unfold threshold targeted
        dsimp only
        have hn := (sub_pos.mpr hp).ne'
        field_simp
        ring, mul_pos_iff_of_pos_left hT, sub_pos]

/-- The exact local effect of the policy on the mass of switchers. -/
theorem switching_deriv (ρ f x upper lower : ℝ)
    (hu : HasDerivAt (e.income.probBelow) upper ((e.targeted ρ x).ordinary))
    (hl : HasDerivAt (e.income.probBelow) lower ((e.targeted ρ x).threshold f)) :
    HasDerivAt (fun t ↦ e.income.probBelow (e.targeted ρ t).ordinary -
      e.income.probBelow ((e.targeted ρ t).threshold f))
      (upper * ρ - lower * (ρ + posterior e.q f * e.damage)) x := by
  have h₁ : HasDerivAt (fun t ↦ e.ordinary + ρ * t) ρ x := by
    simpa using ((hasDerivAt_id' x).const_mul ρ).const_add e.ordinary
  have h₂ : HasDerivAt (fun t ↦ (e.targeted ρ t).threshold f)
      (ρ + posterior e.q f * e.damage) x := by
    simpa [threshold, targeted] using! h₁.sub
      (((hasDerivAt_id' x).const_sub e.base).const_mul (posterior e.q f * e.damage))
  exact (hu.comp x h₁).sub (hl.comp x h₂)

/-- A negative derivative of the switching mass throughout the interval gives
a strict finite comparison after beliefs adjust. At the old equilibrium, the
lower cutoff moves by ρ plus the perceived damage per unit. -/
theorem targeted_cutoff_lt_of_deriv {ρ x y f g : ℝ} (hxy : x < y)
    (hx : (e.targeted ρ x).Regular)
    (hf : (e.targeted ρ y).Equilibrium f) (hg : (e.targeted ρ x).Equilibrium g)
    (hw : 0 < e.weight * e.accepts f)
    (hd : ∀ t ∈ Icc x y, ∃ upper lower : ℝ,
      HasDerivAt (e.income.probBelow) upper (e.targeted ρ t).ordinary ∧
      HasDerivAt (e.income.probBelow) lower ((e.targeted ρ t).threshold f) ∧
      upper * ρ < lower * (ρ + posterior e.q f * e.damage)) :
    (e.targeted ρ y).cutoff f < (e.targeted ρ x).cutoff g := by
  let S := fun t ↦ e.income.probBelow (e.targeted ρ t).ordinary -
    e.income.probBelow ((e.targeted ρ t).threshold f)
  have hs : StrictAntiOn S (Icc x y) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc x y)
    · intro t ht
      obtain ⟨u, l, hu, hl, _⟩ := hd t ht
      exact (e.switching_deriv ρ f t u l hu hl).continuousAt.continuousWithinAt
    · intro t ht
      obtain ⟨u, l, hu, hl, h⟩ := hd t (interior_subset ht)
      unfold S
      rw [(e.switching_deriv ρ f t u l hu hl).deriv]
      exact sub_neg.mpr h
  exact cutoff_lt_of_lt hx hf hg rfl (div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left (hs (left_mem_Icc.mpr hxy.le) (right_mem_Icc.mpr hxy.le) hxy) hw)
    hx.funds)

/-- Proposition 4 as a finite comparison. Impose the paper's sufficient density
inequality along the policy interval at the old equilibrium belief. Moving x down
raises the expenditure cutoff even after voters revise that belief. The price of
campaign funds is held fixed throughout. -/
theorem targeted_cutoff_lt {ρ x y f g : ℝ} (hρ : 0 ≤ ρ) (hxy : x < y)
    (hx : (e.targeted ρ x).Regular)
    (hf : (e.targeted ρ y).Equilibrium f) (hg : (e.targeted ρ x).Equilibrium g)
    (hw : 0 < e.weight * e.accepts f)
    (hd : ∀ t ∈ Icc x y, ∃ upper lower : ℝ,
      HasDerivAt (e.income.probBelow) upper (e.targeted ρ t).ordinary ∧
      HasDerivAt (e.income.probBelow) lower ((e.targeted ρ t).threshold f) ∧
      0 ≤ lower ∧ upper * ρ < lower * (posterior e.q f * e.damage)) :
    (e.targeted ρ y).cutoff f < (e.targeted ρ x).cutoff g := by
  refine e.targeted_cutoff_lt_of_deriv hxy hx hf hg hw ?_
  intro t ht
  obtain ⟨u, l, hu, hl, hl₀, h⟩ := hd t ht
  refine ⟨u, l, hu, hl, ?_⟩
  rw [mul_add]
  exact h.trans_le (le_add_of_nonneg_left (mul_nonneg hl₀ hρ))

end MathEconLibExamples.Hatred.Election
