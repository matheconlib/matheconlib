/-
Copyright (c) 2026 Ritik Jain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ritik Jain
-/
module

import MathEconLib.Decision.ExpectedUtility
import MathEconLibExamples.Decision.ExpectedUtility

/-!
# Expected utility API and regressions

Pin the public theorem statements and check representation and uniqueness in the
probability-ranking and indifference examples.
-/

set_option linter.privateModule false

namespace MathEconLib.Decision.Tests

open MathEconLib.Probability MathEconLib.Preferences MathEconLib.Decision

section Pins

variable {Z : Type*} [Fintype Z] (R : Preference (FinDist Z)) (v w : Z → ℝ)

example : HasExpectedUtilityRepresentation R ↔
    ∃ v : Z → ℝ, R.IsRepresentedBy fun p => p.expect v :=
  Iff.rfl

example : IsMixtureIndependent R ↔ ∀ (p q r : FinDist Z) (α : unitInterval), 0 < (α : ℝ) →
    (q ≼[R] p ↔ FinDist.mixture α q r ≼[R] FinDist.mixture α p r) :=
  isMixtureIndependent_iff

example : IsMixtureContinuous R ↔ ∀ p q r : FinDist Z, q ≺[R] p → r ≺[R] q →
    ∃ α : unitInterval, 0 < (α : ℝ) ∧ (α : ℝ) < 1 ∧ q ~[R] FinDist.mixture α p r :=
  isMixtureContinuous_iff

example (h : R.IsRepresentedBy fun p => p.expect v) : IsMixtureIndependent R :=
  isMixtureIndependent_of_isRepresentedBy h

example (h : R.IsRepresentedBy fun p => p.expect v) : IsMixtureContinuous R :=
  isMixtureContinuous_of_isRepresentedBy h

example (h : R.IsRepresentedBy fun p => p.expect v) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    R.IsRepresentedBy fun p => p.expect fun z => a * v z + b :=
  isRepresentedBy_expect_mul_add h ha b

example (hv : R.IsRepresentedBy fun p => p.expect v) (hw : R.IsRepresentedBy fun p => p.expect w) :
    ∃ a > (0 : ℝ), ∃ b : ℝ, ∀ z, w z = a * v z + b :=
  exists_eq_mul_add_of_isRepresentedBy hv hw

example [DecidableEq Z] (R : CompletePreference (FinDist Z))
    (hC : IsMixtureContinuousOn degenerate R.toPreference)
    (hDB : IsMixtureIndependentOn degenerate binary R.toPreference)
    (hBD : IsMixtureIndependentOn binary degenerate R.toPreference) :
    HasExpectedUtilityRepresentation R.toPreference :=
  hasExpectedUtilityRepresentation_of_isMixtureContinuousOn_of_isMixtureIndependentOn hC hDB hBD

example (R : CompletePreference (FinDist Z)) :
    HasExpectedUtilityRepresentation R.toPreference ↔
      IsMixtureContinuous R.toPreference ∧ IsMixtureIndependent R.toPreference :=
  hasExpectedUtilityRepresentation_iff_isMixtureContinuous_and_isMixtureIndependent

end Pins

section Regressions

open ExpectedUtilityExamples

example : HasExpectedUtilityRepresentation probZero.toPreference :=
  probZero_hasExpectedUtilityRepresentation

example {w : Fin 2 → ℝ} (hw : probZero.IsRepresentedBy fun p ↦ p.expect w) : w 1 < w 0 :=
  lt_of_probZero_isRepresentedBy hw

-- The restricted theorem still gives a representation when all lotteries are indifferent.
example : HasExpectedUtilityRepresentation indifferent.toPreference :=
  indifferent_hasExpectedUtilityRepresentation

example {w : Fin 3 → ℝ} (hw : indifferent.IsRepresentedBy fun p ↦ p.expect w) (y z : Fin 3) :
    w y = w z :=
  eq_of_indifferent_isRepresentedBy hw y z

end Regressions

end MathEconLib.Decision.Tests
