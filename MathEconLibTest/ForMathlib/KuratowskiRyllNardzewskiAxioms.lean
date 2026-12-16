/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import MathEconLib.DynamicProgramming.BellmanInformationOrder
import MathEconLib.DynamicProgramming.MonotoneMeasurableOptimalPolicy
import MathEconLib.ForMathlib.KuratowskiRyllNardzewski

/-!
# Axiom checks for KRN selection, Berge measurable maximizers, Bellman information order

Kept in a non-`module` test file because Lean does not allow `#print axioms`
inside a `module`. Expected: only the standard axioms `propext`,
`Classical.choice`, and `Quot.sound`.
-/

open MathEconLib.DynamicProgramming in
#print axioms FiniteMarkovDecisionProblem.bellman_le_bellman_of_informationLe
open MathEconLib.DynamicProgramming in
#print axioms FiniteMarkovDecisionProblem.optimalValue_le_optimalValue_of_informationLe
open MathEconLib.DynamicProgramming in
#print axioms FiniteMarkovDecisionProblem.value_of_information_nonneg
open MathEconLib.DynamicProgramming in
#print axioms FiniteMarkovDecisionProblem.lt_optimalValue_of_bellman_lt_optimalValue
open MathEconLib.DynamicProgramming in
#print axioms FiniteMarkovDecisionProblem.optimalValue_eq_iff_bellman_eq

#print axioms MathEconLib.WeaklyMeasurable.of_upperHemicontinuous
#print axioms MathEconLib.kuratowski_ryll_nardzewski_measurable_selection
#print axioms MathEconLib.exists_measurable_selection_of_upperHemicontinuous_metric
#print axioms MathEconLib.Berge.exists_measurable_maximizer_selector
#print axioms MathEconLib.Berge.measurable_maximizer_selector_and_value_mono_of_subset
open MathEconLib.DynamicProgramming in
#print axioms exists_measurable_optimal_policy_and_strongSetLE_argmax
open MathEconLib.DynamicProgramming in
#print axioms exists_monotone_measurable_optimal_policy
