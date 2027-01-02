/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.StochasticBellman

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The option to remove persistent orbital debris

While debris remains, an agency may wait or pay c to attempt removal before
this period's harm d. Success with probability q prevents harm immediately.
Otherwise damage is incurred and the debris survives with probability p.
Clearance is absorbing. Failure leaves the option to retry if the debris survives.

Rewards are negative costs. For a shell of exposure x and quadratic damage,
d can be set to k x² / 2. There are no new releases or changes in operator behavior.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.DynamicProgramming.DebrisRemoval

open MathEconLib.Probability MathEconLib.DynamicProgramming.StochasticBellman NNReal

variable (p q : unitInterval) (d c : ℝ) (β : ℝ≥0) (hβ : β < 1)

/-- True state means present, true action means attempt. Only waiting is allowed
after clearance. The attempt cost is paid even on failure. -/
def agency : Model Bool Bool where
  menu s := if s then {false, true} else {false}
  available s := by cases s <;> simp
  reward s a := if s then (if a then -c - (1 - (q : ℝ)) * d else -d) else 0
  row s a :=
    let stay := FinDist.mixture p (FinDist.pure true) (FinDist.pure false)
    if s then (if a then FinDist.mixture q (FinDist.pure false) stay else stay)
    else FinDist.pure false

/-- Value with a fresh choice at every surviving date. -/
def value : ℝ := valueFunction (agency p q d c) β hβ true

/-- Present cost under perpetual waiting. -/
def loss : ℝ := d / (1 - (β : ℝ) * p)

private theorem cleared : valueFunction (agency p q d c) β hβ false = 0 := by
  let M := agency p q d c
  let V := valueFunction M β hβ
  have hz := congrFun (fixed M β hβ) false
  change bellman M β V false = V false at hz
  simp only [bellman, agency, Bool.false_eq_true, ↓reduceIte, score, FinDist.expect_pure, zero_add,
    Finset.sup'_singleton, M] at hz
  apply (mul_eq_zero.mp (show (1 - (β : ℝ)) * V false = 0 by linarith)).resolve_left
  exact (sub_pos.mpr (NNReal.coe_lt_one.mpr hβ)).ne'

/-- Both actions use the same continuation value on survival. -/
theorem recursion :
    let v := value p q d c β hβ
    let w := -d + (β : ℝ) * p * v
    v = max w (-c + (1 - (q : ℝ)) * w) := by
  let M := agency p q d c
  let V := valueFunction M β hβ
  have eqn (s : Bool) : bellman M β V s = V s := congrFun (fixed M β hβ) s
  have hz' : V false = 0 := cleared p q d c β hβ
  have ht := (eqn true).symm
  simp only [bellman, agency, ↓reduceIte, score, Finset.singleton_nonempty, Finset.sup'_insert,
    Bool.false_eq_true, FinDist.expect_mixture, FinDist.expect_pure, smul_eq_mul, hz', mul_zero,
    add_zero, Finset.sup'_singleton, zero_add, M] at ht
  change V true = max (-d + (β : ℝ) * p * V true) (-c + (1 - (q : ℝ)) *
    (-d + (β : ℝ) * p * V true))
  refine ht.trans ?_
  congr 1 <;> ring

private theorem solve_gain {g b u v : ℝ} (hu : 0 < 1 - u) (hv : 0 < 1 - v)
    (he : g = max (u * g) (b + v * g)) : g = max 0 (b / (1 - v)) := by
  have hl : u * g ≤ g := le_trans (le_max_left _ _) he.ge
  have hr : b + v * g ≤ g := le_trans (le_max_right _ _) he.ge
  have hg : 0 ≤ g := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ (1 - u) * g) hu
  refine le_antisymm ?_ (max_le hg ((div_le_iff₀ hv).2 (by linarith)))
  rcases le_total (u * g) (b + v * g) with h | h
  · rw [max_eq_right h] at he
    exact le_max_of_le_right ((le_div_iff₀ hv).2 (by linarith))
  · rw [max_eq_left h] at he
    have hz := (mul_eq_zero.mp (show (1 - u) * g = 0 by linarith)).resolve_left hu.ne'
    exact le_max_of_le_left hz.le

include hβ in
private theorem positive :
    0 < 1 - (β : ℝ) * p ∧ 0 < 1 - (1 - (q : ℝ)) * ((β : ℝ) * p) := by
  have h := mul_le_mul_of_nonneg_left p.property.2 β.coe_nonneg
  have h' := mul_nonneg q.property.1 (mul_nonneg β.coe_nonneg p.property.1)
  constructor <;> linarith [NNReal.coe_lt_one.mpr hβ]

/-- Gain over never attempting removal. The numerator is the one-attempt surplus.
The denominator accounts for additional attempts after failure and survival. -/
theorem option_gain :
    value p q d c β hβ + loss p d β =
      max 0 (((q : ℝ) * loss p d β - c) /
        (1 - (1 - (q : ℝ)) * ((β : ℝ) * p))) := by
  obtain ⟨hu, hv⟩ := positive p q β hβ
  have hd : loss p d β * (1 - (β : ℝ) * p) = d := div_mul_cancel₀ _ hu.ne'
  apply solve_gain hu hv
  have he := recursion p q d c β hβ
  dsimp only at he
  refine (congrArg (· + loss p d β) he).trans ?_
  rw [← max_add_add_right]
  congr 1
  · linarith
  · linarith [congrArg (fun x ↦ (q : ℝ) * x) hd]

/-- Access to removal is strictly valuable exactly below the break-even cost.
A zero success probability or a tie gives no strict improvement for c ≥ 0. -/
theorem pays_iff :
    -loss p d β < value p q d c β hβ ↔ c < (q : ℝ) * loss p d β := by
  rw [neg_lt_iff_pos_add, option_gain, lt_max_iff, lt_div_iff₀ (positive p q β hβ).2]
  simp

/-- Disabling removal by setting success and cost to zero gives the passive benchmark. -/
theorem passive_value : value p 0 d 0 β hβ = -loss p d β := by
  have h := option_gain p 0 d 0 β hβ
  simp only [show ((0 : unitInterval) : ℝ) = 0 from rfl, zero_mul, sub_zero,
    zero_div, max_self] at h
  linarith

/-- An attempt strictly beats waiting even when waiting keeps the option to act
next period, precisely when access to removal has strictly positive value. -/
theorem attempt_iff :
    let V := valueFunction (agency p q d c) β hβ
    score (agency p q d c) β V true false < score (agency p q d c) β V true true ↔
      c < (q : ℝ) * loss p d β := by
  let M := agency p q d c
  let V := valueFunction M β hβ
  have hz' : V false = 0 := cleared p q d c β hβ
  have hv := congrFun (fixed M β hβ) true
  change bellman M β V true = V true at hv
  have hmax : max (score M β V true false) (score M β V true true) = V true := by
    simpa only [bellman, M, agency, ↓reduceIte, Finset.singleton_nonempty, Finset.sup'_insert,
      Finset.sup'_singleton] using hv
  change score M β V true false < score M β V true true ↔ _
  have better (x y : ℝ) : x < y ↔ x < max x y := by simp [lt_max_iff]
  rw [← pays_iff p q d c β hβ, better (score M β V true false), hmax]
  simp only [score, M, agency, Bool.false_eq_true, ↓reduceIte, FinDist.expect_mixture,
    FinDist.expect_pure, smul_eq_mul, hz', mul_zero, add_zero]
  change -d + (β : ℝ) * ((p : ℝ) * V true) < V true ↔ -loss p d β < V true
  unfold loss
  rw [neg_div', div_lt_iff₀ (positive p q β hβ).1]
  constructor <;> intro h <;> linarith

/-- A permanent cohort causes six per period. Each attempt costs three and
succeeds half the time. The one-shot surplus is three, but retries make it four. -/
theorem retry_example :
    value 1 ⟨1 / 2, by constructor <;> norm_num⟩ 6 3 (1 / 2) (by norm_num) +
      loss 1 6 (1 / 2) = 4 := by
  rw [option_gain]
  norm_num [loss]

end MathEconLibExamples.DynamicProgramming.DebrisRemoval
