/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Public signature pins and checked clients for finite decision value. -/

set_option linter.privateModule false

open MathEconLib.Decision MathEconLib.Probability
open scoped BigOperators

section Pins

variable {Θ Y Z A : Type*} [Fintype Θ] [Fintype Y] [Fintype Z] [Fintype A] [Nonempty A]
variable (π : FinDist Θ) (P : Θ → FinDist Y) (u : A → Θ → ℝ)

example (rule : Y → A) : rulePayoff π P u rule = ∑ y, signalPayoff π P u y (rule y) :=
  rulePayoff_eq_sum π P u rule

example (y : Y) (a : A) (h : ∑ θ, π.pmf θ * (P θ).pmf y = 0) :
    signalPayoff π P u y a = 0 :=
  signalPayoff_eq_zero_of_sum_eq_zero π P u y a h

example (rule : Y → A) : rulePayoff π P u rule ≤ decisionValue π P u :=
  rulePayoff_le_decisionValue π P u rule

example : ∃ rule : Y → A, rulePayoff π P u rule = decisionValue π P u :=
  exists_rulePayoff_eq_decisionValue π P u

example (M : Y → FinDist Z) (z : Z) (a : A) :
    signalPayoff π (fun θ ↦ FinDist.finMixture (P θ) M) u z a =
      ∑ y, (M y).pmf z * signalPayoff π P u y a :=
  signalPayoff_garble π P u M z a

example (M : Y → FinDist Z) :
    decisionValue π (fun θ ↦ FinDist.finMixture (P θ) M) u ≤ decisionValue π P u :=
  decisionValue_garble_le π P u M

example : decisionValue π (fun _ ↦ FinDist.pure ()) u ≤ decisionValue π P u :=
  decisionValue_noInfo_le π P u

example [DecidableEq Θ] : decisionValue π P u ≤ decisionValue π (fun θ ↦ FinDist.pure θ) u :=
  decisionValue_le_perfect π P u

end Pins

private noncomputable def symmetricRows (q : unitInterval) (state : Bool) : FinDist Bool :=
  FinDist.mixture q (FinDist.pure state) (FinDist.pure (!state))

private def guessPayoff (guess state : Bool) : ℝ := if guess = state then 1 else 0

private theorem guessValue (q : unitInterval) (hq : 1 / 2 ≤ (q : ℝ)) :
    decisionValue (FinDist.uniform (α := Bool)) (symmetricRows q) guessPayoff = q := by
  have h (y a : Bool) : signalPayoff FinDist.uniform (symmetricRows q) guessPayoff y a =
      if a = y then (q : ℝ) / 2 else (1 - (q : ℝ)) / 2 := by
    cases y <;> cases a <;>
      simp only [signalPayoff, Fintype.sum_bool, FinDist.uniform_pmf, Fintype.card_bool,
        symmetricRows, FinDist.mixture_pmf, FinDist.pure_pmf, guessPayoff] <;>
      norm_num <;> ring
  have hs (y : Bool) : Finset.univ.sup' Finset.univ_nonempty
      (signalPayoff FinDist.uniform (symmetricRows q) guessPayoff y) = (q : ℝ) / 2 := by
    apply le_antisymm
    · apply Finset.sup'_le
      intro a _
      rw [h]
      split <;> linarith
    · have hy := Finset.le_sup' (signalPayoff FinDist.uniform (symmetricRows q) guessPayoff y)
        (Finset.mem_univ y)
      rwa [h y y, ite_eq_left rfl] at hy
  simp only [decisionValue, hs, Fintype.sum_bool]
  ring

private noncomputable def accuracyEighty : unitInterval := ⟨4 / 5, by norm_num⟩
private noncomputable def accuracySixty : unitInterval := ⟨3 / 5, by norm_num⟩
private noncomputable def keepReport : unitInterval := ⟨2 / 3, by norm_num⟩

private theorem garbledRows :
    (fun θ ↦ FinDist.finMixture (symmetricRows accuracyEighty θ) (symmetricRows keepReport)) =
      symmetricRows accuracySixty := by
  funext θ
  apply FinDist.ext
  intro z
  cases θ <;> cases z <;>
    simp only [FinDist.finMixture_pmf, Fintype.sum_bool, symmetricRows, FinDist.mixture_pmf,
      FinDist.pure_pmf] <;>
    norm_num [accuracyEighty, keepReport, accuracySixty]

/-- Flipping an 80%-accurate report with probability 1/3 reduces guessing value to 3/5. -/
example : (3 / 5 : ℝ) ≤ 4 / 5 := by
  have h := decisionValue_garble_le FinDist.uniform (symmetricRows accuracyEighty)
    guessPayoff (symmetricRows keepReport)
  rw [garbledRows, guessValue accuracySixty (by norm_num [accuracySixty]),
    guessValue accuracyEighty (by norm_num [accuracyEighty])] at h
  exact h

example (u : Bool → Bool → ℝ) (a : Bool) :
    signalPayoff FinDist.uniform (fun _ ↦ FinDist.pure false) u true a = 0 :=
  signalPayoff_eq_zero_of_sum_eq_zero _ _ _ _ _ (by
    simp only [FinDist.pure_pmf, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte,
      mul_zero, add_zero])

example (π : FinDist Bool) (P : Bool → FinDist Bool) :
    decisionValue π P (fun (_ : Bool) _ ↦ (-2 : ℝ)) = -2 := by
  obtain ⟨rule, hrule⟩ :=
    exists_rulePayoff_eq_decisionValue π P (fun (_ : Bool) _ ↦ (-2 : ℝ))
  rw [← hrule, rulePayoff]
  simp only [FinDist.expect_const]
