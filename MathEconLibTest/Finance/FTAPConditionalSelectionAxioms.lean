/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
import MathEconLib.Finance.FTAPConditionalSelection

/-!
# Axiom checks for conditional FTAP selection

Kept in a non-`module` test file because Lean does not allow `#print axioms`
inside a `module`. Expected: only `propext`, `Classical.choice`, `Quot.sound`.
-/

open MathEconLib.Finance in
#print axioms exists_pos_weight_of_noArbitrage
open MathEconLib.Finance in
#print axioms exists_conditional_weight_of_noArbitrage
open MathEconLib.Finance in
#print axioms noArbitrage_of_conditional_weight
open MathEconLib.Finance in
#print axioms conditional_noArbitrage_iff
