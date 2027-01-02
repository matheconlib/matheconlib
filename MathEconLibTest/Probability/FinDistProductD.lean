/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib

/-! Pin the probability formula for dependent products through the public import. -/

-- This pin-only module intentionally exports no declarations.
set_option linter.privateModule false

open MathEconLib.Probability

example {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]
    (rows : ∀ i, FinDist (X i)) (x : ∀ i, X i) :
    (FinDist.productD rows).pmf x = ∏ i, (rows i).pmf (x i) :=
  FinDist.productD_pmf rows x
