/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLibExamples
import Mathlib.Tactic.Linarith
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
    (∃ d, Marginals d (1 / 10) (1 / 10) ∧ 200 * rescue d = f) ↔ f ∈ Set.Icc 0 20 := by
  rw [exists_price_iff (p := 1 / 10) (q := 1 / 10) (L := 200)
    (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc])
    (by norm_num)]
  norm_num [min_def, max_def]

example (d : FinDist (Bool × Bool)) (hm : Marginals d (1 / 10) (1 / 10))
    (hind : d (true, true) = (1 / 10) * (1 / 10)) :
    200 * rescue d = 18 := by
  rw [rescue_eq]
  have h := hm.1
  rw [hind] at h
  linarith

example (d : FinDist (Bool × Bool)) :
    200 * rescue d + d.expect (fun x ↦ if x.1 = true ∧ x.2 = true then (200 : ℝ) else 0) ≤
      d.expect (fun x ↦ if x.1 = true then (200 : ℝ) else 0) :=
  (buy_iff_fee_le d 200 _).mpr le_rfl

example (f : ℝ) :
    (∃ d, Marginals d (1 / 10) 1 ∧ 200 * rescue d = f) ↔ f = 0 := by
  rw [exists_price_iff (p := 1 / 10) (q := 1) (L := 200)
    (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc])
    (by norm_num)]
  norm_num [max_def, min_def, Set.Icc_self]
