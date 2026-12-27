/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib.Mechanism

/-!
# Public ordinal group strategy-proofness interface

Check the coalitional implications at arbitrary dependent report and assignment types and pin
the admissible unilateral-update form.
-/

open MathEconLib.Mechanism

universe uI uR uA

variable {I : Type uI} {R : I → Type uR} {A : I → Type uA}
variable {D : Set (Profile R)} {assignment : Profile R → Profile A}
  {preference : Profile R → (i : I) → Preorder (A i)}

example (h : StrongGroupStrategyProofOn D assignment preference) :
    SingletonStrategyProofOn D assignment preference :=
  h.weakGroupStrategyProofOn.singletonStrategyProofOn

example [DecidableEq I] :
    SingletonStrategyProofOn D assignment preference ↔
      ∀ P ∈ D, ∀ i (r : R i), Function.update P i r ∈ D →
        ¬ (preference P i).lt (assignment P i) (assignment (Function.update P i r) i) :=
  singletonStrategyProofOn_iff_update
