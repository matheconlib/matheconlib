/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

import MathEconLib

/-!
# Public statements for finite instruments

Pin the general vector statement and the sharp scalar bound through `import MathEconLib`.
-/

open MathEconLib.Probability

namespace MathEconLibTest.Probability.Instruments

variable {Ω I V : Type*} [Fintype Ω] [DecidableEq I] (d : FinDist Ω) (s : Ω → I)

example [Finite I] [AddCommMonoid V] [Module ℝ V] (e : Ω → V) :
    (∀ z : I → ℝ, d.expect (fun ω ↦ z (s ω) • e ω) = 0) ↔
      ∀ i, ∀ hp : 0 < d.probEvent {ω | s ω = i},
        (d.conditionalOn {ω | s ω = i} hp).expect e = 0 :=
  d.forall_expect_instrument_smul_eq_zero_iff s e

example [Fintype I] (e : Ω → ℝ) :
    IsGreatest {r : ℝ | ∃ z : I → ℝ, (∀ i, |z i| ≤ 1) ∧
      |d.expect (fun ω ↦ z (s ω) * e ω)| = r}
      (∑ i, |d.probEvent {ω | s ω = i} * (d.conditionalOnOrSelf {ω | s ω = i}).expect e|) :=
  d.isGreatest_abs_expect_instrument_mul s e

end MathEconLibTest.Probability.Instruments
