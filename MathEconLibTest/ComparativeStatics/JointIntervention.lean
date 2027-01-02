/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib.ComparativeStatics.JointIntervention

/-! # Public interface checks for JointIntervention -/

set_option linter.privateModule false

open MathEconLib.ComparativeStatics IndustrialResilience ThresholdCascade JointIntervention Finset

variable {ι R : Type*} [DecidableEq ι] [Fintype ι]
  (willing exposed : Finset ι → Finset ι) (shock essential : Finset ι)
  [AddCommMonoid R] [LinearOrder R] (price : ι → R)

example : R := minimumJoint willing exposed shock essential price

example [AddLeftMono R] (hm : Monotone exposed) :
    IsLeast {c : R | ∃ s, Disjoint essential (failures exposed shock s) ∧
      outcome willing s = univ ∧ ∑ i ∈ s, price i = c}
      (minimumJoint willing exposed shock essential price) :=
  minimumJoint_isLeast willing exposed shock essential price hm
