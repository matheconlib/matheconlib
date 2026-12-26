/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib
import Mathlib.Tactic.NormNum

/-! Direction and units of the worst-loss comparison for an 80/20 prior. -/

set_option linter.privateModule false

open MathEconLib.Decision MathEconLib.Probability

private noncomputable def prior : FinDist Bool :=
  ⟨fun s ↦ if s then 4 / 5 else 1 / 5, by intro s; cases s <;> norm_num, by norm_num⟩

private theorem mode : prior.IsMode true := by
  intro s
  cases s <;> norm_num [prior, FinDist.pmf, -FinDist.pmf_eq_coe]

example : menuLoss prior FinDist.pure (fun _ ↦ FinDist.pure ()) = 1 / 5 := by
  rw [menuLoss_perfect_noInfo prior true mode]
  norm_num [prior, FinDist.pmf, -FinDist.pmf_eq_coe]

example : menuLoss prior (fun _ ↦ FinDist.pure ()) FinDist.pure = 0 := by
  apply (menuLoss_eq_zero_iff _ _ _).mpr
  exact fun u ↦ decisionValue_noInfo_le _ _ u

example {A Y Z : Type*} [Fintype A] [Nonempty A] [Fintype Y] [Nonempty Y] [Fintype Z]
    (P : Bool → FinDist Y) (Q : Bool → FinDist Z) (u : A → Bool → ℝ)
    (hu : ∀ a b t, |u b t - u a t| ≤ 200) :
    decisionValue prior P u - decisionValue prior Q u ≤ 40 := by
  refine (decisionValue_sub_le_menuLoss_mul prior P Q u (by norm_num : (0 : ℝ) < 200) hu).trans ?_
  refine (mul_le_mul_of_nonneg_right (menuLoss_le_one_sub_pmf prior P Q true)
    (by norm_num : (0 : ℝ) ≤ 200)).trans ?_
  norm_num [prior, FinDist.pmf, -FinDist.pmf_eq_coe]

section Pins

variable {Θ Y Z A : Type*} [Fintype Θ] [Fintype Y] [Nonempty Y] [Fintype Z]
  [Fintype A] [Nonempty A]

example (π : FinDist Θ) (P : Θ → FinDist Y) (Q : Θ → FinDist Z) :
    ∃ v : Y → Θ → ℝ, v ∈ Set.Icc 0 1 ∧
      decisionValue π P v - decisionValue π Q v = menuLoss π P Q :=
  menuLoss_attained π P Q

example (π : FinDist Θ) (P : Θ → FinDist Y) (Q : Θ → FinDist Z)
    (u : A → Θ → ℝ) (hu : ∀ a b t, |u b t - u a t| ≤ 1) :
    decisionValue π P u - decisionValue π Q u ≤ menuLoss π P Q :=
  decisionValue_sub_le_menuLoss π P Q u hu

example (π : FinDist Θ) (P : Θ → FinDist Y) (Q : Θ → FinDist Z) (d : ℝ) :
    menuLoss π P Q ≤ d ↔ ∀ v : Y → Θ → ℝ, v ∈ Set.Icc 0 1 →
      ∃ r : Z → Y, rulePayoff π P v id - rulePayoff π Q v r ≤ d :=
  menuLoss_le_iff_rulePayoff π P Q d

end Pins
