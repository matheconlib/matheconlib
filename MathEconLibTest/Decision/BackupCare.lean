/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLibExamples
import Mathlib.Tactic.NormNum

/-! # Backup care through the public examples import -/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLibExamples.Decision.BackupCare

example (d : FinDist (Bool × Bool)) (L f : ℝ) :
    f + d.expect (fun x ↦ if x.1 = true ∧ x.2 = true then L else 0) ≤
      d.expect (fun x ↦ if x.1 = true then L else 0) ↔ f ≤ L * rescue d :=
  buy_iff_fee_le d L f

example (p q r : ℝ) :
    (∃ d, Marginals d p q ∧ rescue d = r) ↔
      r ∈ Set.Icc (max 0 (p - q)) (min p (1 - q)) :=
  exists_rescue_prob_iff r

example (f : ℝ) :
    (∃ d, Marginals d (1/10) (1/10) ∧ 200 * rescue d = f) ↔ f ∈ Set.Icc 0 20 := by
  rw [exists_price_iff (by norm_num) (by norm_num) (by norm_num)]
  norm_num

example (d : FinDist (Bool × Bool)) (hind : rescue d = (1/10) * (1 - 1/10)) :
    200 * rescue d = 18 := by
  rw [hind]
  norm_num

example (f : ℝ) :
    (∃ d, Marginals d (1/10) 1 ∧ 200 * rescue d = f) ↔ f = 0 := by
  rw [exists_price_iff (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Set.Icc_self]
