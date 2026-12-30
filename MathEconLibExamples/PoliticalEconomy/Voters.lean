/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import MathEconLib.Probability.FinDist.ConditionalOn
public import MathEconLib.ValueDistribution.Cutoff
public import MathEconLib.ValueDistribution.PostedPrice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Belief, verification and voting in Glaeser's model

A warning may be genuine or fabricated. A voter who pays to check it avoids unnecessary
protection when it is false. The model treats the state as a hypothetical premise and
studies the political incentive to fabricate a warning in the harmless state.

We break ties against checking and against voting for redistribution. Strict lower tails
therefore also describe populations with atoms. The paper uses densities.

Edward L. Glaeser (2005), *The Political Economy of Hatred*, QJE 120(1), 45–86.
[DOI: 10.1162/0033553053327434](https://doi.org/10.1162/0033553053327434).
We follow Section III, Propositions 1–2 of the author's October 26, 2004 draft.
-/

@[expose] public section
noncomputable section

open MathEconLib MathEconLib.Probability Set

namespace MathEconLibExamples.Hatred

/-- Conditional probability of a genuine warning given that a warning was heard.
Here `q` is the prior and `f` the probability of fabrication in the harmless state. -/
def posterior (q f : ℝ) : ℝ := q / (q + (1 - q) * f)

/-- Outcomes in order are a genuine warning, a fabrication and silence. -/
def signals (q f : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) (hf : f ∈ Icc (0 : ℝ) 1) :
    FinDist (Fin 3) :=
  ⟨![q, (1 - q) * f, (1 - q) * (1 - f)], by
    intro i
    fin_cases i
    · exact hq.1
    · exact mul_nonneg (sub_nonneg.mpr hq.2) hf.1
    · exact mul_nonneg (sub_nonneg.mpr hq.2) (sub_nonneg.mpr hf.2)
    , by
      simp [Fin.sum_univ_succ]
      ring⟩

variable {q f : ℝ}

theorem warning_pos (hq : q ∈ Ioc (0 : ℝ) 1) (hf : 0 ≤ f) : 0 < q + (1 - q) * f :=
  add_pos_of_pos_of_nonneg hq.1 (mul_nonneg (sub_nonneg.mpr hq.2) hf)

/-- Bayes' rule on the two warning outcomes. -/
theorem posterior_eq_condProb (hq : q ∈ Ioc (0 : ℝ) 1) (hf : f ∈ Icc (0 : ℝ) 1) :
    posterior q f =
      (signals q f ⟨hq.1.le, hq.2⟩ hf).condProb {i | i ≠ 2} 0 := by
  have he : (signals q f ⟨hq.1.le, hq.2⟩ hf).probEvent {i | i ≠ 2} = q + (1 - q) * f := by
    simp [FinDist.probEvent_eq_sum_ite, signals, Fin.sum_univ_succ]
    rfl
  rw [FinDist.condProb_eq_of_pos _ _ (by decide) (he.symm ▸ warning_pos hq hf.1), he]
  rfl

/-- More frequent fabrication makes a warning less credible. -/
theorem posterior_antitone (hq : q ∈ Ioc (0 : ℝ) 1) :
    AntitoneOn (posterior q) (Icc 0 1) := by
  intro u hu v _ huv
  exact div_le_div_of_nonneg_left hq.1.le (warning_pos hq hu.1)
    (add_le_add_right (mul_le_mul_of_nonneg_left huv (sub_nonneg.mpr hq.2)) _)

/-- Paying `r` for protection reduces damage from `loss` to `residual` in the harmful state. -/
def exposureCost (belief r loss residual : ℝ) (protect : Bool) : ℝ :=
  if protect then r + belief * residual else belief * loss

/-- The protection condition used in the paper, including the cases of fully informed voters. -/
theorem protect_iff (belief r loss residual : ℝ) :
    exposureCost belief r loss residual true < exposureCost belief r loss residual false ↔
      r < belief * (loss - residual) := by
  simp only [exposureCost, ↓reduceIte, Bool.false_eq_true]
  constructor <;> intro h <;> linarith

/-- The saving from verification is the cost of protection times the chance of a false alarm. -/
def searchCutoff (q r f : ℝ) : ℝ := (1 - posterior q f) * r

/-- Proposition 1 in the paper's notation. -/
theorem searchCutoff_eq (hq : q ∈ Ioc (0 : ℝ) 1) (hf : 0 ≤ f) (r : ℝ) :
    searchCutoff q r f = f * (1 - q) * r / (q + (1 - q) * f) := by
  have hp := warning_pos hq hf
  unfold searchCutoff posterior
  field_simp
  ring

/-- Proposition 1. Compare the optimal protection plans, allowing either plan at a tie.
The voter checks only for a strict improvement. -/
theorem search_iff (q f r loss residual cost : ℝ) (hr : 0 ≤ r)
    (hu : r ≤ posterior q f * (loss - residual)) (ht : r ≤ loss - residual) :
    cost + posterior q f * min (r + residual) loss + (1 - posterior q f) * min r 0 <
      min (r + posterior q f * residual) (posterior q f * loss) ↔
    cost < searchCutoff q r f := by
  rw [min_eq_left (show r + residual ≤ loss by linarith), min_eq_right hr,
    min_eq_left (show r + posterior q f * residual ≤ posterior q f * loss by linarith)]
  unfold searchCutoff
  constructor <;> intro h <;> linarith

/-- The opportunity cost of checking is a voter's value for saving the time.
The price of saving that time is the expected saving on unnecessary protection.
Thus refusing to investigate corresponds to buying at the posted price, including
at equality. The type interval only affects the library's incentive statements. -/
theorem skip_search_iff_buy (lo hi q f r cost : ℝ) :
    ¬cost < searchCutoff q r f ↔
      (SingleParameterProblem.postedPriceProblem lo hi (searchCutoff q r f)).strategy cost =
        .buy := by
  by_cases h : cost < searchCutoff q r f
  · rw [SingleParameterProblem.postedPriceProblem_strategy_of_lt_price _ _ _ _ h]
    simp [h]
  rw [SingleParameterProblem.postedPriceProblem_strategy_of_price_le _ _ _ _ (le_of_not_gt h)]
  simp [h]

/-- If `gap` is mean in-group income minus mean out-group income, the out-group's
transfer base is the population mean less its own mean. -/
theorem transfer_base (p inside outside : ℝ) :
    ((1 - p) * inside + p * outside) - outside = (1 - p) * (inside - outside) := by ring

/-- A believer compares the transfer to herself with the perceived extra damage from the
transfer to the out-group. Setting belief to zero gives the ordinary income cutoff. -/
theorem vote_iff {taxGap : ℝ} (ht : 0 < taxGap) (mean income belief damage base : ℝ) :
    0 < taxGap * (mean - income) - belief * damage * (taxGap * base) ↔
      income < mean - belief * damage * base := by
  rw [show taxGap * (mean - income) - belief * damage * (taxGap * base) =
    taxGap * (mean - belief * damage * base - income) by ring, mul_pos_iff_of_pos_left ht, sub_pos]

end MathEconLibExamples.Hatred
