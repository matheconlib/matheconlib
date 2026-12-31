/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.RevealedPreference.RochetBridge
import Mathlib.Tactic.NormNum

/-!
# Two observations with unequal marginal utility of income

The normalized costs coincide after valid positive scaling. Dropping the
multipliers falsely changes the cyclic-monotonicity verdict.
-/

@[expose] public section

namespace MathEconLibExamples.AfriatRochet

open MathEconLib.RevealedPreference
open MathEconLib.Mechanism.DirectMechanism.Quasilinear

/-- Two one-good observations: at price one choose zero, at price two choose one. -/
def price (t : Bool) : Bundle 1 := fun _ => if t then 2 else 1

/-- Chosen one-good quantities. -/
def choice (t : Bool) : Bundle 1 := fun _ => if t then 1 else 0

/-- The observed income-normalizing multipliers give both types unit cost two. -/
def multiplier (t : Bool) : ℝ := if t then 1 else 2

/-- Observed utility of price-normalized linear benefit. -/
def level (t : Bool) : ℝ := if t then 2 else 0

/-- Native Afriat certificate with the fixed positive scaled expenditure. -/
theorem scaled_afriat :
    AfriatInequalities level multiplier price choice := by
  intro s t
  cases s <;> cases t <;>
    norm_num [globalAfriatSupport, level, multiplier, price, choice, dotProduct,
      Fin.sum_univ_one]

/-- The normalized report valuations satisfy native Rochet's cycle test. -/
theorem scaled_cycles :
    CyclicallyMonotone (expenditureValue multiplier price) choice :=
  (exists_afriat_iff_cyclicallyMonotone multiplier price choice).1 ⟨level, scaled_afriat⟩

/-- Positive multipliers cannot be dropped: the raw costs require the same
level difference to be at most one and at least two. -/
theorem unscaled_no_afriat :
    ¬ ∃ U : Bool → ℝ, AfriatInequalities U (fun _ => 1) price choice := by
  rintro ⟨U, hU⟩
  have h₀ := hU true false
  have h₁ := hU false true
  norm_num [globalAfriatSupport, price, choice, dotProduct, Fin.sum_univ_one] at h₀ h₁
  linarith

/-- In the same physical dataset, raw prices give a false negative cycle verdict. -/
theorem unscaled_no_cycles :
    ¬ CyclicallyMonotone (expenditureValue (fun _ => 1) price) choice :=
  fun h => unscaled_no_afriat
    ((exists_afriat_iff_cyclicallyMonotone (fun _ => 1) price choice).2 h)

/-- The translated finite envelope maximizes net value over every real bundle. -/
theorem scaled_global_optimum (t : Bool) (x : Bundle 1) :
    globalAfriatUtility level multiplier price choice x +
      expenditureValue multiplier price t x ≤
    globalAfriatUtility level multiplier price choice (choice t) +
      expenditureValue multiplier price t (choice t) :=
  afriatEnvelope_quasilinear level multiplier price choice scaled_afriat t x

end MathEconLibExamples.AfriatRochet
