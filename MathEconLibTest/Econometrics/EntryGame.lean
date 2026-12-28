/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLibExamples.Econometrics.EntryGame
import Mathlib.Tactic.NormNum

/-! # Equilibrium menus and the sharp identified interval in the entry game -/

open MathEconLib.Examples.Econometrics.EntryGame

example (t : Bool) (a : Profile) :
    (game t).IsNash a ↔ a = firstOnly ∨ (t = true ∧ a = secondOnly) :=
  isNash_iff_menu t a

example : identifiedShares = Set.Icc (1 / 4 : ℝ) 1 :=
  identifiedShares_eq

example : (1 / 4 : ℝ) ∈ identifiedShares := by
  rw [identifiedShares_eq]
  norm_num

example : (1 : ℝ) ∈ identifiedShares := by
  rw [identifiedShares_eq]
  norm_num
