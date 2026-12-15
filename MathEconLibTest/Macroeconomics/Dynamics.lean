/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

import MathEconLibExamples.Macroeconomics.GalorWeil.Composition

/-!
# Testing the demographic transition against household choice

The tests use the public interface of the example module directly.
-/

-- Private regression tests only.
set_option linter.privateModule false

open MathEconLibExamples.Macroeconomics.GalorWeil

namespace MathEconLibTest.Macroeconomics.GalorWeil.Dynamics

example (P : Model) (s : State) (t : ℕ) :
    (path P s t).e = P.education.path (fun i => (path P s i).L) s.e t :=
  P.education_path s t

/-- The population update is exactly the optimum times the current population. -/
example {P : Model} {s : State} {b n : ℝ} (hr : P.Regular)
    (hv : viable P s) (hb : 0 < b)
    (hn : (P.period s).childProblem.IsChoice (z P s) b n) :
    (step P s).L = n * s.L := by
  rw [(Model.births_optimal_iff hr hv hb).mp hn]
  rfl

example {P : Model} {s : State} {w : ℝ} (hr : P.Regular) (hv : viable P s) (hw : 0 < w) :
    P.family.IsChoice (z P s) w (fun e => P.h e (rate P s)) (births P s) (school P s) ↔
    P.family.EducationDemand (fun e => P.h e (rate P s)) (school P s) :=
  Model.family_choice_iff hr hv hw

end MathEconLibTest.Macroeconomics.GalorWeil.Dynamics
