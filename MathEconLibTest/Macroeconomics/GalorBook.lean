/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

import MathEconLibExamples.Macroeconomics.GalorWeil.UnifiedBookRepair

/-!
# Two boundary checks for the Chapter 5 model

At the income cutoff the two policy formulas give the same next state in
the coordinates they share. In the worked example, changing the off-choice
human-capital returns preserves every date at the Malthusian corner.

## References

Oded Galor (2011), *Unified Growth Theory*, Princeton University Press,
Chapter 5, §§5.4–5.6. [Chapter](https://doi.org/10.1515/9781400838868-006).
-/

set_option linter.privateModule false

open MathEconLibExamples.Macroeconomics.GalorWeil

namespace MathEconLibTest.Macroeconomics.GalorBook

open UnifiedBook in
example {P : Model} {s : State} (h : BookAssumptions P) (v : viable P s)
    (cutoff : z P s = frontier P) :
    project (constrainedStep P s) = unconstrainedStep P (project s) := by
  rw [← constrained_step h v cutoff.le]
  exact unconstrained_step h v cutoff.ge

example (t : ℕ) :
    AtMalthusianCorner UnifiedBookExample.model
      (path UnifiedBookExample.model (UnifiedBookExample.transport Historical.start) t) ↔
    AtMalthusianCorner UnifiedBookRepair.model
      (path UnifiedBookRepair.model (UnifiedBookExample.transport Historical.start) t) :=
  (UnifiedBookExample.corner_calendar t).trans (UnifiedBookRepair.corner_calendar t).symm

end MathEconLibTest.Macroeconomics.GalorBook
