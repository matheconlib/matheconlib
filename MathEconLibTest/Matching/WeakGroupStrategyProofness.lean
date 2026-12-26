/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
import MathEconLibExamples.Matching.WeakGroupStrategyProofness

/-!
# Weak versus strong group strategy-proofness regressions

Import the canonical two-seller availability mechanism. The weak property holds for every strict
report profile and coalition; the strong violation is a grand-coalition deviation in which only the
helper changes her report and remains unmatched.
-/

namespace MathEconLibTest.Matching.WeakGroupStrategyProofness

open MathEconLib.Matching MathEconLibExamples.Matching.WeakGroupStrategyProofness

/-- The separation holds on the full report domain, for a feasible mechanism. -/
example : mechanism.FeasibleOn Set.univ ∧ mechanism.WeakGroupStrategyProofOn Set.univ ∧
    ¬ mechanism.StrongGroupStrategyProofOn Set.univ :=
  weak_and_not_strong

/-- The violating deviation is a unilateral report change by the helper. -/
example : deviation = Function.update truthful helper (accepts helper) := deviation_eq_update

/-- The helper's misreport is not a profitable unilateral deviation for her. -/
example : ¬ (truthful helper).lt (mechanism.assignment truthful helper)
    (mechanism.assignment (Function.update truthful helper (accepts helper)) helper) :=
  strategyProofOn_univ truthful trivial helper (accepts helper) trivial

/-- The coalition benefits the beneficiary strictly while the helper is indifferent. -/
example : mechanism.assignment truthful beneficiary = none ∧
    mechanism.assignment deviation beneficiary = some beneficiaryContract ∧
    mechanism.assignment truthful helper = none ∧
    mechanism.assignment deviation helper = none :=
  ⟨assignment_beneficiary_truthful, assignment_beneficiary_deviation,
    assignment_helper _, assignment_helper _⟩

/-- Weak group strategy-proofness rules out the same deviation as a strict improvement for all. -/
example : ¬ ∀ s ∈ (Set.univ : Set Bool),
    (truthful s).lt (mechanism.assignment truthful s) (mechanism.assignment deviation s) :=
  weakGroupStrategyProofOn_univ truthful Set.univ deviation ⟨helper, trivial⟩
    ⟨trivial, trivial, fun _ hs ↦ (hs trivial).elim⟩

end MathEconLibTest.Matching.WeakGroupStrategyProofness
