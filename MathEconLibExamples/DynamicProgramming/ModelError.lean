/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.ModelError
public import MathEconLibExamples.DynamicProgramming.Harvest

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Sharp planning errors for water supply

A productive water source pays `r` per period of operation. It fails permanently
with probability `q` after operating. Retirement pays zero. Compare guaranteed
supply at flow `R` with a source paying `R - ε` and facing failure probability δ.
This adapts the absorbing-state construction in Lobel and Parr (2024), §3.4,
<https://arxiv.org/abs/2406.16249>, adding a retirement option.

A second example compares two supply technologies with a recurring decision
until permanent success or failure. Misranking them can cost twice the bound
on value prediction, even when both kinds of model error are present.
-/

@[expose] public noncomputable section

open MathEconLib.Probability MathEconLib.DynamicProgramming.StochasticBellman NNReal

namespace MathEconLib.Examples.DynamicProgramming.ModelError

/-- State true means productive and action true means operate. -/
def source (r : ℝ) (q : Harvest.Prob) : Model Bool Bool :=
  { Harvest.two ⟨1 - q.val, sub_nonneg.mpr q.property.2, sub_le_self _ q.property.1⟩
      Harvest.zeroProb with
    reward := fun s a ↦ if s && a then r else 0 }

variable (β : ℝ≥0) (hβ : β < 1)

/-- A nonnegative operating return makes continued use optimal. -/
theorem source_value (q : Harvest.Prob) {r : ℝ} (hr : 0 ≤ r) :
    valueFunction (source r q) β hβ true =
      r / (1 - (β : ℝ) + (β : ℝ) * q.val) := by
  let M := source r q
  let c := r / (1 - (β : ℝ) + (β : ℝ) * q.val)
  let x := fun s : Bool ↦ if s then c else 0
  have hb : (β : ℝ) < 1 := hβ
  have hd := add_pos_of_pos_of_nonneg (sub_pos.mpr hb)
    (mul_nonneg β.coe_nonneg q.property.1)
  have hc : c * (1 - (β : ℝ) + (β : ℝ) * q.val) = r := div_mul_cancel₀ _ hd.ne'
  have hn : 0 ≤ c := div_nonneg hr hd.le
  have hu (s a : Bool) : score M β x s a = if s && a then c else 0 := by
    cases s <;> cases a <;>
      simp [M, source, score, Harvest.two, FinDist.expect_eq_sum, FinDist.pmf, x,
        Harvest.coin, Harvest.zeroProb]
    linarith only [hc]
  suffices valueFunction M β hβ = x from congrFun this true
  symm
  apply (contracts M β hβ).fixedPoint_unique
  funext s
  obtain ⟨a, _, h⟩ := attained M β x s
  have lo := score_le_bellman M β x s (a := true) (Finset.mem_univ _)
  rw [hu] at lo
  apply le_antisymm
  · rw [h, hu]
    cases s <;> cases a <;> simp [x, hn]
  · simpa [x] using lo

/-- Among two-state two-action models the one-sided prediction bound is attained
for every discount, every nonnegative flow error at most R and every TV tolerance
between zero and one. Values of infeasible actions are irrelevant. -/
theorem worst_prediction {R ε : ℝ} (he : 0 ≤ ε) (hr : ε ≤ R) (δ : Harvest.Prob) :
    IsGreatest {g : ℝ | ∃ M N : Model Bool Bool,
      (∀ s, M.menu s ⊆ N.menu s) ∧
      (∀ s, ∀ a ∈ M.menu s, ∀ t, ∀ b ∈ N.menu t, M.reward s a - N.reward t b ≤ R) ∧
      (∀ s, ∀ a ∈ M.menu s, M.reward s a - N.reward s a ≤ ε) ∧
      (∀ s, ∀ a ∈ M.menu s, tv (M.row s a) (N.row s a) ≤ δ.val) ∧
      g = valueFunction M β hβ true - valueFunction N β hβ true}
      ((ε + (β : ℝ) * δ.val * (R / (1 - (β : ℝ)))) / (1 - (β : ℝ) + (β : ℝ) * δ.val)) := by
  constructor
  · refine ⟨source R Harvest.zeroProb, source (R - ε) δ, fun _ ↦ fun _ h ↦ h,
      ?_, ?_, ?_, ?_⟩
    · intro s a _ t b _
      change (if s && a then R else 0) - (if t && b then R - ε else 0) ≤ R
      split_ifs <;> linarith
    · intro s a _
      change (if s && a then R else 0) - (if s && a then R - ε else 0) ≤ ε
      split_ifs <;> linarith
    · intro s a _
      cases s <;> cases a <;>
        simp [source, Harvest.two, Harvest.tv_coin, Harvest.zeroProb, δ.property.1,
          abs_of_nonneg δ.property.1]
    · rw [source_value β hβ _ (he.trans hr), source_value β hβ _ (sub_nonneg.mpr hr)]
      simp only [Harvest.zeroProb, mul_zero, add_zero]
      have hb : (β : ℝ) < 1 := hβ
      have hc := div_mul_cancel₀ R (sub_pos.mpr hb).ne'
      have hd := add_pos_of_pos_of_nonneg (sub_pos.mpr hb)
        (mul_nonneg β.coe_nonneg δ.property.1)
      apply (div_eq_iff hd.ne').mpr
      linarith only [hc, div_mul_cancel₀ (R - ε) hd.ne']
  · rintro _ ⟨M, N, hm, hR, hf, ht, rfl⟩
    exact value_sub_le_of_model_error M N β hβ hr δ.property.1 hm hR hf ht true

/-- At `none` choose a technology. With probability one half the decision recurs.
Otherwise supply becomes permanently available (`some true`) or fails (`some false`).
The forecast reverses which technology secures supply upon resolution. -/
def project (forecast : Bool) : Model (Option Bool) Bool where
  menu _ := Finset.univ
  available _ := ⟨true, Finset.mem_univ _⟩
  reward s a := match s with
    | some b => if b then 1 else 0
    | none => if forecast then (if a then 3/4 else 1/4) else (if a then 1 else 0)
  row s a := match s with
    | some b => FinDist.pure (some b)
    | none => FinDist.mixture ⟨1/2, by norm_num, by norm_num⟩ (FinDist.pure none)
        (FinDist.pure (some (if forecast then !a else a)))

/-- The reward range is one, the flow error is at most one quarter, and the
transition error in total variation is at most one half. -/
theorem project_errors :
    let M := project false
    let N := project true
    (∀ s a t b, |M.reward s a - N.reward t b| ≤ 1) ∧
    (∀ s a, |M.reward s a - N.reward s a| ≤ 1/4) ∧
    (∀ s a, tv (M.row s a) (N.row s a) ≤ 1/2) := by
  intro M N
  refine ⟨?_, ?_, ?_⟩
  · have hu (f : Bool) (s : Option Bool) (a : Bool) :
        0 ≤ (project f).reward s a ∧ (project f).reward s a ≤ 1 := by
      rcases s with _ | (_ | _) <;> cases a <;> cases f <;> norm_num [project]
    intro s a t b
    change |(project false).reward s a - (project true).reward t b| ≤ 1
    rw [abs_le]
    constructor <;> linarith only [hu false s a, hu true t b]
  · rintro (_ | (_ | _)) a <;> cases a <;> norm_num [M, N, project]
  · rintro (_ | (_ | _)) a <;> cases a <;>
      simp only [M, N, project, tv, Fintype.sum_option, Fintype.sum_bool,
        FinDist.mixture_pmf, FinDist.pure_pmf] <;> norm_num

private def payoff (z : ℝ) (s : Option Bool) : ℝ :=
  match s with
  | none => z
  | some b => if b then 2 else 0

/-- The forecast ties. Choosing technology false is optimal there and costs
exactly two under the actual dynamics, twice the prediction allowance. -/
theorem twice_prediction (hb : (β : ℝ) = 1 / 2) :
    let M := project false
    let N := project true
    let π := fun _ : Option Bool ↦ false
    let allowance := (1/4 + (β : ℝ) * (1/2) * (1 / (1 - (β : ℝ)))) /
      (1 - (β : ℝ) + (β : ℝ) * (1/2))
    policyStep N β π (valueFunction N β hβ) = valueFunction N β hβ ∧
    ∃ x : Option Bool → ℝ, policyStep M β π x = x ∧
      valueFunction M β hβ none - x none = 2 * allowance ∧ allowance = 1 := by
  intro M N π allowance
  have sx : policyStep M β π (payoff 0) = payoff 0 := by
    funext s
    rcases s with _ | (_ | _) <;>
      norm_num [policyStep, score, M, project, π, FinDist.expect_mixture,
        FinDist.expect_pure, payoff, hb]
  have sy (s : Option Bool) (a : Bool) : score N β (payoff 1) s a = payoff 1 s := by
    rcases s with _ | (_ | _) <;> cases a <;>
      norm_num [score, N, project, FinDist.expect_mixture, FinDist.expect_pure, payoff, hb]
  have vy : valueFunction N β hβ = payoff 1 := by
    symm
    apply (contracts N β hβ).fixedPoint_unique
    funext s
    obtain ⟨a, _, ha⟩ := attained N β (payoff 1) s
    exact ha.trans (sy s a)
  have vx : valueFunction M β hβ = payoff 2 := by
    symm
    apply (contracts M β hβ).fixedPoint_unique
    funext s
    obtain ⟨a, _, ha⟩ := attained M β (payoff 2) s
    have h := score_le_bellman M β (payoff 2) s (a := true) (Finset.mem_univ _)
    rw [ha] at h ⊢
    rcases s with _ | (_ | _) <;> cases a <;>
      norm_num [score, M, project, FinDist.expect_mixture, FinDist.expect_pure, payoff, hb] at h <;>
      norm_num [score, M, project, FinDist.expect_mixture, FinDist.expect_pure, payoff, hb]
  have opt : policyStep N β π (valueFunction N β hβ) = valueFunction N β hβ := by
    rw [vy]
    exact funext fun s ↦ sy s (π s)
  obtain ⟨hr, hf, ht⟩ := project_errors
  have bound := policy_loss_le_of_model_error M N β hβ (R := 1) (ε := 1/4) (δ := 1/2)
    (by norm_num) (by norm_num) rfl (fun i a _ j b _ ↦ hr i a j b)
    (fun i a _ ↦ hf i a) (fun i a _ ↦ ht i a) π (fun _ ↦ Finset.mem_univ _) _ _ sx opt none
  rw [sub_self, zero_add] at bound
  refine ⟨opt, payoff 0, sx, le_antisymm bound ?_, ?_⟩ <;>
    norm_num [allowance, vx, payoff, hb]

end MathEconLib.Examples.DynamicProgramming.ModelError
