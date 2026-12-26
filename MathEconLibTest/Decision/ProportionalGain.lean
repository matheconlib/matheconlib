/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/

import MathEconLib

/-! # Proportional gain comparison through the umbrella import -/

example {u : ℝ → ℝ} (hu : ConvexOn ℝ Set.univ (fun x => u (Real.exp x)))
    {a b k : ℝ} (ha : 0 < a) (hab : a ≤ b) (hk : 1 ≤ k) :
    u (k * a) - u a ≤ u (k * b) - u b :=
  MathEconLib.Decision.utilityGain_le_of_logConsumption_convex hu ha hab hk
