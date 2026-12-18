/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib

/-!
# Public import for finite joint laws

Pin the marginal sums and the module-valued expectation formula. A point-mass weight lets us
change a genuinely different off-support row while keeping the joint law fixed.
-/

open BigOperators
open MathEconLib.Probability MathEconLib.Probability.FinDist

namespace MathEconLibTest.Probability.FinDistJointLaw

section Signatures

variable {X Y : Type*} [Fintype X] [Fintype Y]
  (w : FinDist X) (k : X → FinDist Y)

example (x : X) : ∑ y, jointLaw w k (x, y) = w x :=
  sum_jointLaw_fst w k x

example (y : Y) : ∑ x, jointLaw w k (x, y) = finMixture w k y :=
  sum_jointLaw_snd w k y

example {V : Type*} [AddCommMonoid V] [Module ℝ V] (f : X × Y → V) :
    (jointLaw w k).expect f = w.expect fun x ↦ (k x).expect fun y ↦ f (x, y) :=
  expect_jointLaw w k f

example (k' : X → FinDist Y) (h : ∀ x, 0 < w x → k x = k' x) :
    jointLaw w k = jointLaw w k' :=
  jointLaw_congr_on_support h

end Signatures

example :
    let w : FinDist Bool := FinDist.pure false
    let k : Bool → FinDist Bool := fun _ ↦ FinDist.pure false
    let k' : Bool → FinDist Bool := FinDist.pure
    jointLaw w k = jointLaw w k' ∧ k true ≠ k' true := by
  dsimp only
  refine ⟨jointLaw_congr_on_support ?_, ?_⟩
  · intro x hx
    cases x with
    | false => rfl
    | true => simp at hx
  · intro h
    have hmass := congrArg (fun (d : FinDist Bool) ↦ d false) h
    norm_num at hmass

end MathEconLibTest.Probability.FinDistJointLaw
