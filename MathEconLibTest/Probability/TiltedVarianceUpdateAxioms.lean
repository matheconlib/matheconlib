/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import MathEconLib.Probability.TiltedVarianceUpdate

/-!
# Axiom checks for the tilted variance update identity

Kept in a non-`module` test file because Lean does not allow `#print axioms`
inside a `module`. Expected: only `propext`, `Classical.choice`, `Quot.sound`.
-/

open MathEconLib.Probability.TiltedVariance

#print axioms wVar_add
#print axioms wVar_append
#print axioms wVar_append_sub_wVar
#print axioms wVar_append_sub_wVar_numerator
#print axioms wVar_le_wVar_append_iff
#print axioms hasDerivAt_logPart
#print axioms hasDerivAt_tiltMean
#print axioms hasDerivAt_appendLogRatio
#print axioms hasDerivAt_appendLogSlope
#print axioms appendCurvature_eq
#print axioms convexOn_appendLogRatio_iff
#print axioms convexOn_appendLogRatio_iff_numerator
#print axioms wVar_append_lt_example
#print axioms not_forall_wVar_le_wVar_append
#print axioms appendCurvature_example_zero
#print axioms not_convexOn_appendLogRatio_example

#print axioms wMass_pmf
#print axioms wMean_pmf
#print axioms wVar_pmf
#print axioms hasDerivAt_logPart_pmf
