/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import MathEconLib.Probability.TiltIdentity
import MathEconLibTest.Probability.TiltIdentity

/-!
# Axiom checks for the tilt identity

Kept in a non-`module` test file because Lean does not allow `#print axioms`
inside a `module`. Expected: only `propext`, `Classical.choice`, `Quot.sound`.
-/

open MathEconLib.Probability in
#print axioms tvDist_eq_sum_abs_tilt
open MathEconLib.Probability in
#print axioms tvDist_eq_expect_abs_tilt
open MathEconLib.Probability in
#print axioms binaryMI_eq_sum_tiltU
open MathEconLib.Probability in
#print axioms binaryMI_eq_expect_tiltU
open MathEconLib.Probability in
#print axioms tvDist_eq_one_of_disjoint
open MathEconLib.Probability in
#print axioms abs_tilt_eq_one_of_disjoint
open MathEconLib.Probability in
#print axioms sum_abs_tilt_eq_one_of_disjoint
open MathEconLibTest.TiltIdentity in
#print axioms tvDist_coin
open MathEconLibTest.TiltIdentity in
#print axioms tvDist_erasure
open MathEconLibTest.TiltIdentity in
#print axioms tiltAgainst_ne_tvDist_erasure
open MathEconLibTest.TiltIdentity in
#print axioms signed_combination_separates
open MathEconLibTest.TiltIdentity in
#print axioms coin_combination_gt
open MathEconLibTest.TiltIdentity in
#print axioms erasure_combination_lt
