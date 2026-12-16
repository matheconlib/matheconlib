/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib.Matching

/-! # Public import for the stable contract-count bound -/

open MathEconLib.Matching

example {B S C : Type*} (M : Market B S C) (hsub : M.Substitutable)
    (hlad : M.SizeMonotone) {A Y : Set C} (hAfin : A.Finite) (hYfin : Y.Finite)
    (hA : M.Stable A) (hY : M.IndRational Y) :
    Y.ncard + (A ∩ Y).ncard ≤ 2 * A.ncard :=
  M.ncard_add_ncard_inter_le_two_mul_ncard_of_stable hsub hlad hAfin hYfin hA hY

example {B S C : Type*} (M : Market B S C) (hsub : M.Substitutable)
    (hlad : M.SizeMonotone) {A Y : Set C} (hAfin : A.Finite) (hYfin : Y.Finite)
    (hA : ∀ z : C, ¬ M.Blocks A {z}) (hY : M.IndRational Y) :
    (Y \ A).ncard ≤ 2 * (A \ Y).ncard :=
  M.ncard_sdiff_le_two_mul_ncard_sdiff_of_no_singleton_block hsub hlad hAfin hYfin hA hY
