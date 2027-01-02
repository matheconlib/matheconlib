/-
Copyright (c) 2026 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

import MathEconLib

/-!
# Compliance restrictions: definitions through the library import

Pin the three definitions with `import MathEconLib` alone, so that a missing library export fails
the build.
-/

set_option linter.privateModule false

open MathEconLib.CausalInference
open PotentialResponse

namespace CompliancePublicImportTest

variable {Z Ω T ι : Type*} (D : PotentialResponse Z Ω T) (S : Set Ω) (E : Z → Z → Prop)
  (A : ι → Set T)

example (B : Set T) (z z' : Z) :
    NoExit D S B z z' = ∀ ω ∈ S, D z ω ∈ B → D z' ω ∈ B := rfl

example : EventwiseMonotone D S E A =
    ∀ ⦃z z'⦄, E z z' → ∀ i, NoExit D S (A i) z z' ∨ NoExit D S (A i) z' z := rfl

example : UniformlyMonotone D S E A =
    ∀ ⦃z z'⦄, E z z' → (∀ i, NoExit D S (A i) z z') ∨ ∀ i, NoExit D S (A i) z' z := rfl

end CompliancePublicImportTest
