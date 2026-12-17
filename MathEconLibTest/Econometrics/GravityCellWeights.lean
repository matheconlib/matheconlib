/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLibExamples.Econometrics.GravityLevelNLS.CellWeights

/-!
# Compatibility pins for gravity cell weights

Both pins compare the losses for every candidate border factor and scale.
-/

-- This module only contains `example`s, which are never public.
set_option linter.privateModule false

open MathEconLib.Statistics.ProfiledLevelNLS
open MathEconLib.Examples.Econometrics.GravityLevelNLS

example (p : Border × ℝ) : weightedRSS (fun _ => 1) p = levelRSS data shape p :=
  weightedRSS_allCells p

example (p : Border × ℝ) : weightedRSS dropZeroWeights p = levelRSS positiveData positiveShape p :=
  weightedRSS_dropZeroCell p
