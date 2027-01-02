/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

import MathEconLibExamples.Econometrics.DiDAdjustment
import Mathlib.Tactic.NormNum

/-! # Constructed two-stratum population adjustment checks
These laws and arm mean changes are stipulated. The adjusted contrast is 2. Its causal
interpretation would require separate identification premises. No data or inference is used. -/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.Examples.Econometrics.StaggeredDiD.Adjustment

namespace MathEconLibTest.Econometrics.DiDAdjustment

noncomputable def p : FinDist (Fin 2) :=
  ⟨![3 / 4, 1 / 4], by constructor <;> norm_num [Fin.forall_fin_two, Fin.sum_univ_two]⟩
noncomputable def q : FinDist (Fin 2) :=
  ⟨![1 / 4, 3 / 4], by constructor <;> norm_num [Fin.forall_fin_two, Fin.sum_univ_two]⟩
@[simp] lemma p_apply (x : Fin 2) : p x = ![(3 : ℝ) / 4, 1 / 4] x := rfl
@[simp] lemma q_apply (x : Fin 2) : q x = ![(1 : ℝ) / 4, 3 / 4] x := rfl
def a : Fin 2 → ℝ := ![2, 6]
def b : Fin 2 → ℝ := ![0, 4]

lemma overlap : Overlap p q := by
  intro x _
  fin_cases x <;> norm_num

lemma adjusted : p.expect (a - b) = 2 := by
  norm_num [FinDist.expect, Fin.sum_univ_two, a, b]

-- Raw difference in arm changes is zero despite the adjusted contrast of two.
example : p.expect a - q.expect b = 0 := by
  norm_num [FinDist.expect, Fin.sum_univ_two, a, b]

example : p.expect a - p.expect b = 2 := by
  rw [regressionAdjustment_eq, adjusted]

example : p.expect a - q.expect (fun x ↦ ratio p q x * b x) = 2 := by
  rw [inverseProbability_eq p q a b overlap, adjusted]

-- The constant-one regression is wrong, but the correct ratio still recovers two.
example : score p q a b 1 (ratio p q) = 2 := by
  rw [score_ratio_eq p q a b 1 overlap, adjusted]

-- Constant-one weights are wrong, but the correct regression still recovers two.
example : score p q a b b 1 = 2 := by
  rw [doublyRobust_eq p q a b b 1 (.inl rfl), adjusted]

-- Both wrong together give zero, with exact remainder minus two.
example : score p q a b 1 1 = 0 ∧ remainder p q b 1 1 = -2 := by
  norm_num [score, remainder, FinDist.expect, Fin.sum_univ_two, a, b]

example : q.expect (ratio p q) = 1 := expect_ratio p q overlap

example : |score p q a b 1 1 - p.expect (a - b)| ≤ 2 * 3 := by
  apply abs_score_sub_le p q a b 1 1 overlap (by norm_num : (0 : ℝ) ≤ 2)
  · intro x; fin_cases x <;> norm_num [ratio]
  · intro x; fin_cases x <;> norm_num [b]

-- The arms are normalized separately. With prior 1/3, raw odds underweight controls.
example :
    let odds := fun x ↦ propensity p q (1 / 3) x / (1 - propensity p q (1 / 3) x)
    score p q a b 0 odds = 5 / 2 ∧
      score p q a b 0 (fun x ↦ odds x / q.expect odds) = 2 := by
  dsimp only
  constructor
  · norm_num [score, propensity, FinDist.expect, Fin.sum_univ_two, a, b]
  · simp_rw [normalized_propensity_odds_eq p q (by norm_num : (0 : ℝ) < 1 / 3)
      (by norm_num) overlap]
    rw [score_ratio_eq p q a b 0 overlap, adjusted]

-- With disjoint supports, equal source moments can give different target contrasts.
example :
    let target := FinDist.pure (1 : Fin 2)
    let source := FinDist.pure (0 : Fin 2)
    let noChange : Fin 2 → ℝ := 0
    let changeOffSupport : Fin 2 → ℝ := ![0, 1]
    ¬ Overlap target source ∧
      (∀ x, source x * noChange x = source x * changeOffSupport x) ∧
      target.expect (noChange - noChange) = 0 ∧
      target.expect (noChange - changeOffSupport) = -1 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have hsource := h 1 (by norm_num)
    norm_num at hsource
  · intro x
    fin_cases x <;> norm_num
  · norm_num [FinDist.expect_pure]
  · norm_num [FinDist.expect_pure]

end MathEconLibTest.Econometrics.DiDAdjustment
