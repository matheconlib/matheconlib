/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Decision.RateDistortion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A fair bit has no finite supporting price at zero information

Guessing improves linearly in the correlation of a symmetric channel, while
information costs at most the correlation squared. This separates strong
duality from dual attainment in a two-state decision problem.
-/

@[expose] public section
noncomputable section

namespace MathEconLib.Examples.FairBitPrice
open Probability Decision.Channel BudgetPrice

/-- Equiprobable binary states. -/
def prior : FinDist Bool :=
  ⟨fun _ ↦ 1/2, fun _ ↦ by norm_num, by rw [Fintype.sum_bool]; norm_num⟩

/-- A correct prediction pays one. -/
def guess (s a : Bool) : ℝ := if a = s then 1 else 0

/-- A binary symmetric channel of correlation t. -/
def signal (t : ℝ) (h : 0 < t) (k : t < 1) (s : Bool) : FinDist Bool :=
  ⟨fun a ↦ if a = s then (1+t)/2 else (1-t)/2,
    fun a ↦ by dsimp only; split <;> linarith, by
      cases s <;> simp <;> ring⟩

theorem no_information_payoff (K : Bool → FinDist Bool) (h : information prior K ≤ 0) :
    average prior guess K = 1/2 := by
  have he := (information_eq_zero_iff prior K).mp (h.antisymm (information_nonneg _ _))
  have heq : (K true).pmf true = (K false).pmf true :=
    (he true (by change (0:ℝ) < 1/2; norm_num) true).trans
      (he false (by change (0:ℝ) < 1/2; norm_num) true).symm
  have hs := (K false).sum_one
  rw [Fintype.sum_bool] at hs
  unfold average
  simp only [Fintype.sum_bool, guess, heq, ↓reduceIte, Bool.false_eq_true,
    Bool.true_eq_false, mul_zero, mul_one, add_zero, zero_add]
  change 1/2 * (K false).pmf true + 1/2 * (K false).pmf false = (1:ℝ)/2
  linarith

theorem signal_payoff {t : ℝ} (h : 0 < t) (k : t < 1) :
    average prior guess (signal t h k) = (1+t)/2 := by
  simp only [average, prior, guess, signal, Fintype.sum_bool, FinDist.pmf,
    ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
  ring

private lemma log_bound {x : ℝ} (hx : 0 < x) :
    x * Real.log x ≤ x * (Real.log (1/2) + (2*x-1)) := by
  have l := Real.log_le_sub_one_of_pos (div_pos hx (show (0:ℝ) < 1/2 by norm_num))
  rw [Real.log_div hx.ne' (by norm_num)] at l
  apply mul_le_mul_of_nonneg_left _ hx.le
  linarith

theorem signal_information_le {t : ℝ} (h : 0 < t) (k : t < 1) :
    information prior (signal t h k) ≤ t^2 := by
  have hm (a : Bool) : marginal prior (signal t h k) a = 1/2 := by
    cases a <;> simp only [marginal, prior, signal, Fintype.sum_bool, FinDist.pmf,
      ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] <;> ring
  simp only [information, hm, Fintype.sum_bool]
  simp only [prior, signal, FinDist.pmf, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
  linarith [log_bound (x := (1+t)/2) (by linarith),
    log_bound (x := (1-t)/2) (by linarith)]

/-- At zero budget every finite nonnegative price is beaten by a noisy prediction. -/
theorem no_finite_price (K : Bool → FinDist Bool) (p : ℝ) :
    ¬ Supports (information prior) (average prior guess) 0 K p := by
  intro hp
  have hn := hp.2.1
  let t := 1 / (2*p+2)
  have hd : 1 < 2*p+2 := by linarith
  have ht : 0 < t := one_div_pos.mpr (by linarith)
  have hk : t < 1 := (div_lt_one (by linarith : 0 < 2*p+2)).mpr hd
  have he : t * (2*p+2) = 1 := div_mul_cancel₀ _ (by linarith)
  have ho := hp.2.2 (signal t ht hk)
  rw [no_information_payoff K hp.1, signal_payoff, sub_zero] at ho
  have hc := mul_le_mul_of_nonneg_left (signal_information_le ht hk) hn
  linarith [congrArg (fun x : ℝ ↦ x*t) he, sq_pos_of_pos ht]

end MathEconLib.Examples.FairBitPrice
