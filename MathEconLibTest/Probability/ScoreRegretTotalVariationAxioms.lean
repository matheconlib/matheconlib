/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import MathEconLib.Probability.ScoreRegretTotalVariation

/-!
# Axiom checks for score regret → TV recovery

Kept in a non-`module` test file because Lean does not allow `#print axioms`
inside a `module`. Expected: only `propext`, `Classical.choice`, `Quot.sound`.
-/

open MathEconLib.Probability in
#print axioms tvDist_le_sqrt_of_regret_bound
open MathEconLib.Probability in
#print axioms abs_expectedPayoff_sub_le_tvDist
open MathEconLib.Probability in
#print axioms tvDist_sq_le_card_div_four_mul_brierRegret
open MathEconLib.Probability in
#print axioms brierRegret_eq_two_mul_tvDist_sq_binary
open MathEconLib.Probability in
#print axioms tvDist_eq_sqrt_brierRegret_div_two_binary
open MathEconLib.Probability in
#print axioms two_mul_sq_sub_le_binary_logRegret
open MathEconLib.Probability in
#print axioms two_mul_tvDist_sq_le_logRegret
open MathEconLib.Probability in
#print axioms tvDist_le_sqrt_logRegret_div_two
open MathEconLib.Probability in
#print axioms tsum_discounted_coupling_loss
open MathEconLib.Probability in
#print axioms abs_discountedValue_sub_le
open MathEconLib.Probability in
#print axioms discountedValueLossBound_mono
