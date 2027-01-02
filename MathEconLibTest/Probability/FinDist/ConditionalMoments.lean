/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib

/-! # Total covariance and total variance through the public import -/

open MathEconLib.Probability

variable {Ω G : Type*} [Fintype Ω] [DecidableEq G] {d : FinDist Ω} {g : Ω → G}
  {X Y : Ω → ℝ} {m n : G → ℝ}

example (hm : d.IsFiberMean g X m) (hn : d.IsFiberMean g Y n) :
    d.covariance X Y = d.covariance (m ∘ g) (n ∘ g) +
      d.expect (fun i ↦ (d.conditionalOnOrSelf {j | g j = g i}).covariance X Y) :=
  hm.total_covariance hn

example (hm : d.IsFiberMean g X m) :
    d.variance X = d.variance (m ∘ g) +
      d.expect (fun i ↦ (d.conditionalOnOrSelf {j | g j = g i}).variance X) :=
  hm.total_variance
