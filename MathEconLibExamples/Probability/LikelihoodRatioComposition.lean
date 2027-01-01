/-
Copyright (c) 2026 Yoon-Jong Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoon-Jong Lee
-/
module

public import MathEconLib.Probability.FinDist.LikelihoodRatio
public import MathEconLib.Probability.FinDist.MonotoneTransition
public import MathEconLib.Probability.FinDist.StochasticDominance

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Finite TP₂ composition and likelihood-ratio preservation: worked examples

Checked applications of `FinDist.likelihoodRatioLEOn_finMixture`,
`FinDist.expect_le_expect_of_likelihoodRatioLEOn`, and the measure-level `StochasticLE` bridge:

* **Two-row binary symmetric channel (BSC) client**: input rows on `Fin 2` with high-state
  probabilities `1/4` and `3/4` mixed through a binary symmetric channel with crossover `1/4`
  remain `LikelihoodRatioLEOn`-ordered. The high-outcome bonus (`0` at `0`, `1` at `1`) has
  expectations `3/8` and `5/8`, compared both directly via
  `FinDist.expect_le_expect_of_likelihoodRatioLEOn` (without measurable-space hypotheses) and via
  `FinDist.stochasticLE_toMeasure_of_likelihoodRatioLE` and
  `FinDist.monotone_expect_iff_stochasticLE_rows`.
* **Boundary cases** confirming the division-free cross-product criterion needs no positivity or
  full-support assumptions:
  1. degenerate endpoints `q = 0` and `p = 1` (including the noiseless crossover `ε = 0` kernel);
  2. common zero columns on `Fin 3` where pairs `0 < 2` straddling the zero atom `1` stay
     LR-ordered;
  3. ordered disjoint supports on `Fin 4` (`{0, 1}` strictly below `{2, 3}`);
  4. tied identical rows `p = q = 1/2`.
-/

@[expose] public noncomputable section

open MeasureTheory MathEconLib MathEconLib.Probability

namespace MathEconLibExamples.Probability.LikelihoodRatioComposition

/-! ## Shared weights and binary channel primitives -/

/-- The weight `1 / 4` in `[0, 1]`. -/
def quarter : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩

/-- The weight `1 / 2` in `[0, 1]`. -/
def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The weight `3 / 4` in `[0, 1]`. -/
def threeQuarters : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩

/-- The Bernoulli distribution on `Fin 2` with high-state (`1`) probability `p`. -/
def bernoulliFin2 (p : unitInterval) : FinDist (Fin 2) :=
  FinDist.mixture p (FinDist.pure 1) (FinDist.pure 0)

private lemma bernoulliFin2_pmf_zero (p : unitInterval) :
    (bernoulliFin2 p).pmf 0 = 1 - (p : ℝ) := by
  rw [bernoulliFin2, FinDist.mixture_pmf, FinDist.pure_pmf, FinDist.pure_pmf]
  simp

private lemma bernoulliFin2_pmf_one (p : unitInterval) :
    (bernoulliFin2 p).pmf 1 = (p : ℝ) := by
  rw [bernoulliFin2, FinDist.mixture_pmf, FinDist.pure_pmf, FinDist.pure_pmf]
  simp

private lemma bernoulliFin2_expect (p : unitInterval) (f : Fin 2 → ℝ) :
    (bernoulliFin2 p).expect f = (p : ℝ) * f 1 + (1 - (p : ℝ)) * f 0 := by
  simp [bernoulliFin2, FinDist.expect_mixture, FinDist.expect_pure]

/-- Bernoulli laws on `Fin 2` are ordered by `LikelihoodRatioLEOn` whenever `q ≤ p`,
including the degenerate endpoints `q = 0`, `p = 1`, and ties `p = q`. -/
theorem bernoulliFin2_likelihoodRatioLEOn {q p : unitInterval} (hqp : (q : ℝ) ≤ (p : ℝ)) :
    LikelihoodRatioLEOn (bernoulliFin2 q).pmf (bernoulliFin2 p).pmf := by
  intro x y hxy
  fin_cases x <;> fin_cases y <;> dsimp only
  · exact le_rfl
  · change (bernoulliFin2 p).pmf 0 * (bernoulliFin2 q).pmf 1 ≤
      (bernoulliFin2 p).pmf 1 * (bernoulliFin2 q).pmf 0
    rw [bernoulliFin2_pmf_zero, bernoulliFin2_pmf_one,
      bernoulliFin2_pmf_zero, bernoulliFin2_pmf_one]
    nlinarith
  · exact absurd hxy (by decide)
  · exact le_rfl

/-- Binary symmetric channel on `Fin 2` with crossover probability `ε`: state `0` flips to `1`
with probability `ε`, and state `1` flips to `0` with probability `ε`. -/
def bscKernel (ε : unitInterval) : Fin 2 → FinDist (Fin 2)
  | 0 => bernoulliFin2 ε
  | 1 => FinDist.mixture ε (FinDist.pure 0) (FinDist.pure 1)

private lemma bscKernel_pmf_zero_zero (ε : unitInterval) :
    (bscKernel ε 0).pmf 0 = 1 - (ε : ℝ) :=
  bernoulliFin2_pmf_zero ε

private lemma bscKernel_pmf_zero_one (ε : unitInterval) :
    (bscKernel ε 0).pmf 1 = (ε : ℝ) :=
  bernoulliFin2_pmf_one ε

private lemma bscKernel_pmf_one_zero (ε : unitInterval) :
    (bscKernel ε 1).pmf 0 = (ε : ℝ) := by
  rw [bscKernel, FinDist.mixture_pmf, FinDist.pure_pmf, FinDist.pure_pmf]
  simp

private lemma bscKernel_pmf_one_one (ε : unitInterval) :
    (bscKernel ε 1).pmf 1 = 1 - (ε : ℝ) := by
  rw [bscKernel, FinDist.mixture_pmf, FinDist.pure_pmf, FinDist.pure_pmf]
  simp

/-- A binary symmetric channel with crossover `ε ≤ 1 / 2` is rowwise `LikelihoodRatioLEOn`-ordered,
including the noiseless boundary `ε = 0` and uninformative boundary `ε = 1 / 2`. -/
theorem bscKernel_likelihoodRatioLEOn {ε : unitInterval} (hε : (ε : ℝ) ≤ 1 / 2) :
    ∀ i j : Fin 2, i ≤ j → LikelihoodRatioLEOn (bscKernel ε i).pmf (bscKernel ε j).pmf := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp only
  · exact LikelihoodRatioLEOn.refl _
  · intro x y hxy
    fin_cases x <;> fin_cases y <;> dsimp only
    · exact le_rfl
    · change (bscKernel ε 1).pmf 0 * (bscKernel ε 0).pmf 1 ≤
        (bscKernel ε 1).pmf 1 * (bscKernel ε 0).pmf 0
      rw [bscKernel_pmf_zero_zero, bscKernel_pmf_zero_one,
        bscKernel_pmf_one_zero, bscKernel_pmf_one_one]
      nlinarith
    · exact absurd hxy (by decide)
    · exact le_rfl
  · exact absurd hij (by decide)
  · exact LikelihoodRatioLEOn.refl _

/-! ## Two-row binary symmetric channel client (`1/4`, `3/4`, crossover `1/4`) -/

/-- Low input distribution with high-state probability `1 / 4`. -/
def lowInput : FinDist (Fin 2) := bernoulliFin2 quarter

/-- High input distribution with high-state probability `3 / 4`. -/
def highInput : FinDist (Fin 2) := bernoulliFin2 threeQuarters

/-- Binary symmetric channel with crossover probability `1 / 4`. -/
def bscQuarter : Fin 2 → FinDist (Fin 2) := bscKernel quarter

/-- Mixed output distribution from `lowInput` through `bscQuarter`. -/
def mixedLow : FinDist (Fin 2) := FinDist.finMixture lowInput bscQuarter

/-- Mixed output distribution from `highInput` through `bscQuarter`. -/
def mixedHigh : FinDist (Fin 2) := FinDist.finMixture highInput bscQuarter

/-- Two-row family indexing `mixedLow` (`0`) and `mixedHigh` (`1`). -/
def mixedRows : Fin 2 → FinDist (Fin 2)
  | 0 => mixedLow
  | 1 => mixedHigh

/-- High-outcome audit bonus paying `0` on `0` and `1` on `1`. -/
def highOutcomeBonus : Fin 2 → ℝ := fun y ↦ if y = 0 then 0 else 1

/-- The high-outcome bonus is monotone. -/
theorem monotone_highOutcomeBonus : Monotone highOutcomeBonus := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp [highOutcomeBonus] at hab ⊢

/-- The low and high input rows are ordered by `LikelihoodRatioLEOn`. -/
theorem lowInput_likelihoodRatioLEOn_highInput :
    LikelihoodRatioLEOn lowInput.pmf highInput.pmf :=
  bernoulliFin2_likelihoodRatioLEOn (by norm_num [quarter, threeQuarters])

/-- The crossover-`1/4` binary symmetric channel is rowwise `LikelihoodRatioLEOn`-ordered. -/
theorem bscQuarter_likelihoodRatioLEOn :
    ∀ i j : Fin 2, i ≤ j → LikelihoodRatioLEOn (bscQuarter i).pmf (bscQuarter j).pmf :=
  bscKernel_likelihoodRatioLEOn (by norm_num [quarter])

/-- **Checked mixture application.** Mixing `lowInput` and `highInput` through `bscQuarter`
preserves `LikelihoodRatioLEOn`. -/
theorem mixedLow_likelihoodRatioLEOn_mixedHigh :
    LikelihoodRatioLEOn mixedLow.pmf mixedHigh.pmf :=
  FinDist.likelihoodRatioLEOn_finMixture lowInput_likelihoodRatioLEOn_highInput
    bscQuarter bscQuarter_likelihoodRatioLEOn

/-- Direct measurable-free comparison of expected monotone payoffs on the mixed BSC outputs. -/
theorem expect_mixedLow_le_mixedHigh {u : Fin 2 → ℝ} (hu : Monotone u) :
    mixedLow.expect u ≤ mixedHigh.expect u :=
  FinDist.expect_le_expect_of_likelihoodRatioLEOn mixedLow_likelihoodRatioLEOn_mixedHigh hu

/-- Exact expected high-outcome bonus under `mixedLow` is `3 / 8`. -/
theorem expect_mixedLow_highOutcomeBonus :
    mixedLow.expect highOutcomeBonus = 3 / 8 := by
  rw [mixedLow, FinDist.expect_finMixture, lowInput, bernoulliFin2_expect]
  simp only [bscQuarter, bscKernel, bernoulliFin2_expect, FinDist.expect_mixture,
    FinDist.expect_pure, highOutcomeBonus, quarter]
  norm_num

/-- Exact expected high-outcome bonus under `mixedHigh` is `5 / 8`. -/
theorem expect_mixedHigh_highOutcomeBonus :
    mixedHigh.expect highOutcomeBonus = 5 / 8 := by
  rw [mixedHigh, FinDist.expect_finMixture, highInput, bernoulliFin2_expect]
  simp only [bscQuarter, bscKernel, bernoulliFin2_expect, FinDist.expect_mixture,
    FinDist.expect_pure, highOutcomeBonus, quarter, threeQuarters]
  norm_num

/-- Measure-level first-order stochastic dominance for the mixed BSC rows via the `#558` bridge. -/
theorem mixedLow_stochasticLE_mixedHigh :
    StochasticLE mixedLow.toMeasure mixedHigh.toMeasure :=
  FinDist.stochasticLE_toMeasure_of_likelihoodRatioLE mixedLow_likelihoodRatioLEOn_mixedHigh

/-- The two-row mixed family is stochastically increasing and therefore preserves monotonicity of
every increasing real continuation payoff via `FinDist.monotone_expect_iff_stochasticLE_rows`. -/
theorem monotone_expect_mixedRows :
    ∀ u : Fin 2 → ℝ, Monotone u → Monotone (fun i ↦ (mixedRows i).expect u) := by
  refine (FinDist.monotone_expect_iff_stochasticLE_rows mixedRows).2 fun i j hij ↦ ?_
  fin_cases i <;> fin_cases j
  · exact StochasticLE.refl _
  · exact mixedLow_stochasticLE_mixedHigh
  · exact absurd hij (by decide)
  · exact StochasticLE.refl _

/-! ## Boundary case 1: degenerate endpoints (`q = 0`, `p = 1`) -/

/-- Degenerate `q = 0` input row (point mass at `0`). -/
def zeroInput : FinDist (Fin 2) := bernoulliFin2 0

/-- Degenerate `p = 1` input row (point mass at `1`). -/
def oneInput : FinDist (Fin 2) := bernoulliFin2 1

/-- Degenerate endpoints `q = 0` and `p = 1` satisfy `LikelihoodRatioLEOn`. -/
theorem endpoint_input_likelihoodRatioLEOn :
    LikelihoodRatioLEOn zeroInput.pmf oneInput.pmf :=
  bernoulliFin2_likelihoodRatioLEOn (by norm_num)

/-- Mixing the `q = 0` and `p = 1` endpoints through `bscQuarter` preserves
`LikelihoodRatioLEOn`. -/
theorem endpoint_mixed_bscQuarter :
    LikelihoodRatioLEOn (FinDist.finMixture zeroInput bscQuarter).pmf
      (FinDist.finMixture oneInput bscQuarter).pmf :=
  FinDist.likelihoodRatioLEOn_finMixture endpoint_input_likelihoodRatioLEOn
    bscQuarter bscQuarter_likelihoodRatioLEOn

/-- Mixing the `q = 0` and `p = 1` endpoints through the noiseless (`ε = 0`) channel also
preserves `LikelihoodRatioLEOn`, with zero entries in both inputs and kernel rows. -/
theorem endpoint_mixed_noiseless :
    LikelihoodRatioLEOn (FinDist.finMixture zeroInput (bscKernel 0)).pmf
      (FinDist.finMixture oneInput (bscKernel 0)).pmf :=
  FinDist.likelihoodRatioLEOn_finMixture endpoint_input_likelihoodRatioLEOn
    (bscKernel 0) (bscKernel_likelihoodRatioLEOn (by norm_num))

/-! ## Boundary case 2: common zero columns (`Fin 3`) -/

/-- Distribution `(3/4, 0, 1/4)` on `Fin 3` with zero mass on the middle atom `1`. -/
def lowZeroMid : FinDist (Fin 3) :=
  FinDist.mixture threeQuarters (FinDist.pure 0) (FinDist.pure 2)

/-- Distribution `(1/4, 0, 3/4)` on `Fin 3` with zero mass on the middle atom `1`. -/
def highZeroMid : FinDist (Fin 3) :=
  FinDist.mixture quarter (FinDist.pure 0) (FinDist.pure 2)

/-- A 3×3 kernel on `Fin 3` whose rows all assign zero mass to the middle output atom `1`:
`0 ↦ (3/4, 0, 1/4)`, `1 ↦ (1/2, 0, 1/2)`, `2 ↦ (1/4, 0, 3/4)`. -/
def zeroMidKernel : Fin 3 → FinDist (Fin 3)
  | 0 => lowZeroMid
  | 1 => FinDist.mixture half (FinDist.pure 0) (FinDist.pure 2)
  | 2 => highZeroMid

/-- Both input rows and every kernel row place zero mass on the middle atom `1`. -/
theorem zeroMid_common_zero_column :
    lowZeroMid.pmf 1 = 0 ∧ highZeroMid.pmf 1 = 0 ∧
      ∀ i : Fin 3, (zeroMidKernel i).pmf 1 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [lowZeroMid, threeQuarters, ← FinDist.pmf_eq_coe, FinDist.mixture_pmf,
      FinDist.pure_pmf]
  · norm_num [highZeroMid, quarter, ← FinDist.pmf_eq_coe, FinDist.mixture_pmf, FinDist.pure_pmf]
  · intro i
    fin_cases i <;>
      norm_num [zeroMidKernel, lowZeroMid, highZeroMid, quarter, half, threeQuarters,
        ← FinDist.pmf_eq_coe, FinDist.mixture_pmf, FinDist.pure_pmf]

/-- The common-zero-column input rows are ordered by `LikelihoodRatioLEOn`, including the pair
`0 < 2` straddling the zero column `1`. -/
theorem lowZeroMid_likelihoodRatioLEOn_highZeroMid :
    LikelihoodRatioLEOn lowZeroMid.pmf highZeroMid.pmf := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> norm_num at hab
  all_goals
    norm_num [lowZeroMid, highZeroMid, quarter, threeQuarters, ← FinDist.pmf_eq_coe,
      FinDist.mixture_pmf, FinDist.pure_pmf]

/-- The common-zero-column kernel is rowwise `LikelihoodRatioLEOn`-ordered. -/
theorem zeroMidKernel_likelihoodRatioLEOn :
    ∀ i j : Fin 3, i ≤ j → LikelihoodRatioLEOn (zeroMidKernel i).pmf (zeroMidKernel j).pmf := by
  intro i j hij a b hab
  fin_cases i <;> fin_cases j <;> norm_num at hij
  all_goals fin_cases a <;> fin_cases b <;> norm_num at hab
  all_goals
    norm_num [zeroMidKernel, lowZeroMid, highZeroMid, quarter, half, threeQuarters,
      ← FinDist.pmf_eq_coe, FinDist.mixture_pmf, FinDist.pure_pmf]

/-- Mixing across a common zero column preserves `LikelihoodRatioLEOn` (including pairs straddling
the common zero output atom `1`), while keeping mass `0` on atom `1`. -/
theorem zeroMid_mixed_likelihoodRatioLEOn :
    LikelihoodRatioLEOn (FinDist.finMixture lowZeroMid zeroMidKernel).pmf
      (FinDist.finMixture highZeroMid zeroMidKernel).pmf :=
  FinDist.likelihoodRatioLEOn_finMixture lowZeroMid_likelihoodRatioLEOn_highZeroMid
    zeroMidKernel zeroMidKernel_likelihoodRatioLEOn

/-- The mixed distributions still share the common zero output column at atom `1`. -/
theorem zeroMid_mixed_pmf_one :
    (FinDist.finMixture lowZeroMid zeroMidKernel).pmf 1 = 0 ∧
      (FinDist.finMixture highZeroMid zeroMidKernel).pmf 1 = 0 := by
  rcases zeroMid_common_zero_column with ⟨_, _, hK⟩
  constructor <;> simp only [FinDist.finMixture_pmf, hK, mul_zero, Finset.sum_const_zero]

/-! ## Boundary case 3: ordered disjoint supports (`Fin 4`) -/

/-- Distribution supported strictly on the lower block `{0, 1}` of `Fin 4`. -/
def lowDisjoint : FinDist (Fin 4) :=
  FinDist.mixture half (FinDist.pure 0) (FinDist.pure 1)

/-- Distribution supported strictly on the upper block `{2, 3}` of `Fin 4`. -/
def highDisjoint : FinDist (Fin 4) :=
  FinDist.mixture half (FinDist.pure 2) (FinDist.pure 3)

/-- A 4×4 block-ordered kernel keeping `{0, 1}` below `{2, 3}`:
`0 ↦ δ₀`, `1 ↦ (1/2, 1/2, 0, 0)`, `2 ↦ (0, 0, 1/2, 1/2)`, `3 ↦ δ₃`. -/
def blockDisjointKernel : Fin 4 → FinDist (Fin 4)
  | 0 => FinDist.pure 0
  | 1 => lowDisjoint
  | 2 => highDisjoint
  | 3 => FinDist.pure 3

/-- The input distributions `lowDisjoint` and `highDisjoint` have disjoint supports. -/
theorem lowDisjoint_highDisjoint_disjoint :
    ∀ i : Fin 4, ¬ (0 < lowDisjoint.pmf i ∧ 0 < highDisjoint.pmf i) := by
  intro i
  fin_cases i <;>
    norm_num [lowDisjoint, highDisjoint, half, ← FinDist.pmf_eq_coe, FinDist.mixture_pmf,
      FinDist.pure_pmf]

/-- Ordered disjoint-support inputs satisfy `LikelihoodRatioLEOn`. -/
theorem lowDisjoint_likelihoodRatioLEOn_highDisjoint :
    LikelihoodRatioLEOn lowDisjoint.pmf highDisjoint.pmf := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> norm_num at hab
  all_goals
    norm_num [lowDisjoint, highDisjoint, half, ← FinDist.pmf_eq_coe, FinDist.mixture_pmf,
      FinDist.pure_pmf]

/-- The block-disjoint kernel on `Fin 4` is rowwise `LikelihoodRatioLEOn`-ordered. -/
theorem blockDisjointKernel_likelihoodRatioLEOn :
    ∀ i j : Fin 4, i ≤ j →
      LikelihoodRatioLEOn (blockDisjointKernel i).pmf (blockDisjointKernel j).pmf := by
  intro i j hij a b hab
  fin_cases i <;> fin_cases j <;> norm_num at hij
  all_goals fin_cases a <;> fin_cases b <;> norm_num at hab
  all_goals
    norm_num [blockDisjointKernel, lowDisjoint, highDisjoint, half, ← FinDist.pmf_eq_coe,
      FinDist.mixture_pmf, FinDist.pure_pmf]

/-- Composition preserves `LikelihoodRatioLEOn` for ordered disjoint supports. -/
theorem disjoint_mixed_likelihoodRatioLEOn :
    LikelihoodRatioLEOn (FinDist.finMixture lowDisjoint blockDisjointKernel).pmf
      (FinDist.finMixture highDisjoint blockDisjointKernel).pmf :=
  FinDist.likelihoodRatioLEOn_finMixture lowDisjoint_likelihoodRatioLEOn_highDisjoint
    blockDisjointKernel blockDisjointKernel_likelihoodRatioLEOn

/-! ## Boundary case 4: tied identical rows (`p = q = 1 / 2`) -/

/-- Fair binary input row with high-state probability `1 / 2`. -/
def tiedInput : FinDist (Fin 2) := bernoulliFin2 half

/-- Identical input rows (`p = q = 1 / 2`) stay `LikelihoodRatioLEOn`-ordered after mixing. -/
theorem tied_mixed_likelihoodRatioLEOn :
    LikelihoodRatioLEOn (FinDist.finMixture tiedInput bscQuarter).pmf
      (FinDist.finMixture tiedInput bscQuarter).pmf :=
  FinDist.likelihoodRatioLEOn_finMixture (bernoulliFin2_likelihoodRatioLEOn le_rfl)
    bscQuarter bscQuarter_likelihoodRatioLEOn

/-- Under the tied fair input `p = q = 1 / 2`, the expected high-outcome bonus is `1 / 2`. -/
theorem tied_mixed_expect_highOutcomeBonus :
    (FinDist.finMixture tiedInput bscQuarter).expect highOutcomeBonus = 1 / 2 := by
  rw [FinDist.expect_finMixture, tiedInput, bernoulliFin2_expect]
  simp only [bscQuarter, bscKernel, bernoulliFin2_expect, FinDist.expect_mixture,
    FinDist.expect_pure, highOutcomeBonus, half, quarter]
  norm_num

end MathEconLibExamples.Probability.LikelihoodRatioComposition
