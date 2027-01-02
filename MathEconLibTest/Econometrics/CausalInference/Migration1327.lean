/-
Copyright (c) 2027 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

import MathEconLibTest.Econometrics.CausalInference.Migration598
import MathEconLibExamples.Econometrics.StaggeredDiD.SensitivityPanel

/-!
# A result of #1327 from the shared difference-in-differences module

The statement is that of #1327.
-/

set_option linter.privateModule false

open MeasureTheory ProbabilityTheory MathEconLib.Probability MathEconLib.CausalInference
open MathEconLib.Examples.Econometrics.StaggeredDiD

namespace DiDMigrationTest

variable {Ω : Type*} [Fintype Ω]

/-- `Design.contrast_eq` in #1327. -/
theorem contrast_eq {K : Type*} {D : Panel Ω} (A : Sensitivity.Design D K)
    {Y : Sensitivity.Schedule Ω} (h : Sensitivity.Design.Consistent D Y) (ha : A.Limited Y)
    (c : K) : A.contrast c = A.att Y + A.gap Y c := by
  let P : Panel Ω := { D with potential := Y }
  have hz (s : ℤ) (hs : s ≤ A.t) : effect P (A.control c) (A.hc c) s = 0 :=
    effect_eq_zero P _ _ _ fun i hi ↦ by
      cases hk : A.control c with
      | none => rfl
      | some k =>
        have := A.safe c k hk
        exact ha s k i (hi.trans hk) (by omega)
  have hb : effect P (some A.g) A.hg A.b = 0 :=
    effect_eq_zero P _ _ _ fun i hi ↦ ha A.b A.g i hi A.before
  have := finite_did P (some A.g) (A.control c) (b := A.b) (t := A.t) A.hg (A.hc c)
    fun s _ ↦ h s
  have h1 := A.before
  have h2 := A.after
  rw [hb, hz A.t le_rfl, hz A.b (by omega)] at this
  change A.contrast c = A.gap Y c + (A.att Y - 0 - (0 - 0)) at this
  rw [this]
  ring

end DiDMigrationTest
