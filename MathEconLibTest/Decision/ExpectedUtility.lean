/-
Copyright (c) 2026 Ritik Jain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ritik Jain
-/
module

import MathEconLibExamples.Decision.ExpectedUtility

/-!
# Expected utility regressions

Check representation and uniqueness in the probability-ranking and indifference examples.
-/

set_option linter.privateModule false

namespace MathEconLib.Decision.Tests

open MathEconLib.Probability MathEconLib.Preferences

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

end MathEconLib.Decision.Tests
