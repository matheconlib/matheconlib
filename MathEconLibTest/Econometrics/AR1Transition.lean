/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

import MathEconLibExamples.Econometrics.AR1Transition
import Mathlib.Tactic.NormNum

/-!
# Exact arithmetic checks for AR(1) interpolation

Independent downstream reductions check signed extrapolation, the derivative
with a moving upper endpoint, and clamping on a degenerate grid.
-/

-- This module only contains `example`s, which are never public.
set_option linter.privateModule false

open MathEconLib.Examples.Econometrics.AR1Transition

namespace AR1TransitionCompatibility

-- A forecast of 3 on the grid [0, 2] extrapolates with signed weights.
example :
    transition (fun (_ : Bool) (_ : Unit) => false) (fun _ _ => true)
      (fun _ => 1) (fun _ => 0) 3 0 0 (fun j => if j then 2 else 0) false false = -1 / 2 ∧
    transition (fun (_ : Bool) (_ : Unit) => false) (fun _ _ => true)
      (fun _ => 1) (fun _ => 0) 3 0 0 (fun j => if j then 2 else 0) false true = 3 / 2 := by
  norm_num [transition, branch, fraction]

-- With intercept derivative 1 and upper endpoint derivative 1, u' = (2 - 3) / 4.
example :
    transitionDeriv (fun (_ : Bool) (_ : Unit) => false) (fun _ _ => true)
      (fun _ => 1) (fun _ => 0) 3 0 0 (fun j => if j then 2 else 0)
      1 0 0 (fun j => if j then 1 else 0) false true = -1 / 4 := by
  norm_num [transitionDeriv, branchDeriv, fractionDeriv]

-- Equal neighbors select a constant endpoint even with a zero grid gap.
example :
    transition (fun (_ : Bool) (_ : Unit) => false) (fun _ _ => false)
      (fun _ => 1) (fun _ => 0) 3 0 0 (fun _ => 0) false false = 1 ∧
    transitionDeriv (fun (_ : Bool) (_ : Unit) => false) (fun _ _ => false)
      (fun _ => 1) (fun _ => 0) 3 0 0 (fun _ => 0)
      1 0 0 (fun _ => 1) false false = 0 := by
  norm_num [transition, branch, transitionDeriv, branchDeriv]

end AR1TransitionCompatibility
