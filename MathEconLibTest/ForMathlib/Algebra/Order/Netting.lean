/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib.ForMathlib.Algebra.Order.Netting
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-! Test the public API on the algebra shared by two distinct pooling examples. -/

namespace MathEconLibTest.Netting

open MathEconLib.Netting

variable {T : Type*} [Fintype T]

/-- Aquaculture: reused capacity equals separate purchases minus pooled purchases. -/
example (a : T → ℝ) :
    min (∑ t, max (a t) 0) (∑ t, max (-a t) 0) =
      (∑ t, max (a t) 0) - max (∑ t, a t) 0 :=
  matched_eq_saved Finset.univ a

/-- Inventory: isolated shortage minus pooled shortage equals matched transfers. -/
example (x : T → ℝ) :
    (∑ i, max (x i) 0) - max (∑ i, x i) 0 =
      min (∑ i, max (x i) 0) (∑ i, max (-x i) 0) :=
  (matched_eq_saved Finset.univ x).symm

/-- Positive savings arise within one family, not across unrelated states or services. -/
example (x : T → ℝ) :
    0 < min (∑ i, max (x i) 0) (∑ i, max (-x i) 0) ↔
      (∃ i, 0 < x i) ∧ ∃ j, x j < 0 := by
  change 0 < min (∑ i, (x i)⁺) (∑ i, (x i)⁻) ↔ _
  simpa only [Finset.mem_univ, true_and] using matched_pos_iff Finset.univ x

/-- Backhaul: the same accounting prices reductions in absolute imbalance twice. -/
example (a b : ℝ) :
    2 * min (max a 0 + max b 0) (max (-a) 0 + max (-b) 0) =
      |a| + |b| - |a + b| := by
  change 2 * min (a⁺ + b⁺) (a⁻ + b⁻) = |a| + |b| - |a + b|
  simpa [Fintype.sum_bool] using
    two_mul_matched_eq_abs Finset.univ (fun t : Bool ↦ if t then a else b)

/-- Exact matching and strictness on a deficit of five and spare capacity of three. -/
example : min (∑ t : Bool, max (if t then (5 : ℝ) else -3) 0)
    (∑ t : Bool, max (-(if t then (5 : ℝ) else -3)) 0) = 3 := by
  norm_num [Fintype.sum_bool]

end MathEconLibTest.Netting
