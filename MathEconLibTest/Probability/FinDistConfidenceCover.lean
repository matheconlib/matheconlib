/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-!
# Finite confidence cover through the public import

Pin the finite mean-coverage feasibility interface and distinguish it from per-law coverage.
-/

set_option linter.privateModule false

open MathEconLib.Probability
open MathEconLib.Probability.FinDist.ConfidenceCover

variable {Z : Type*} [Fintype Z]

example (p q : FinDist Z) (ε K : ℝ) :
    (∃ D : Z → FinDist (Fin 3), meanFailure p q D ≤ ε ∧
        wideCost p q (wideFraction D) ≤ K) ↔
      ∃ x : Z → unitInterval, (1 - p.tv q) / 2 - ε ≤ coverGain p q x ∧
        wideCost p q x ≤ K :=
  mean_coverage_iff_fractional_cover p q ε K

example : pA.tv qA = 1 / 2 ∧ pB.tv qB = 1 / 2 := same_tv

example :
    ∃ D : Unit → FinDist (Fin 3),
      meanFailure (FinDist.pure ()) (FinDist.pure ()) D = 1 / 10 ∧
        rightFailure (FinDist.pure ()) D = 1 / 5 :=
  average_not_per_law
