/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

import MathEconLib

/-! # Dependent product expectations through the public import -/

open MathEconLib.Probability

variable {ι : Type*} [Fintype ι]

example {κ : ι → Type*} [DecidableEq ι] [∀ i, Fintype (κ i)]
    (p : ∀ i, FinDist (κ i)) (g : ∀ i, κ i → ℝ) :
    (FinDist.productD p).expect (fun v ↦ ∏ i, g i (v i)) = ∏ i, (p i).expect (g i) :=
  FinDist.expect_productD_prod p g
