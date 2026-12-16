/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.StaggeredDiD.Study
public import MathEconLibExamples.Econometrics.DiDEventStudy

/-!
# Event time as a special case of a weighted study

Each cohort at the selected lag supplies one comparison. The same cohort weights
recover the event-time effect and the raw contrast as population quantities.
-/

@[expose] public noncomputable section

open MathEconLib.Probability

namespace MathEconLib.Examples.Econometrics.StaggeredDiD

variable {Ω : Type*} [Fintype Ω] {D : Panel Ω}

namespace EventStudy

variable {G : Finset ℤ} {lag : ℕ} (S : EventStudy D G lag) (w : FinDist G)

/-- A single event time is a study indexed by cohorts, with one control cohort per cell. -/
def asStudy : Study D G Unit where
  cell g := Comparison.single (S.window g) (S.target_pos g) (S.control_pos g)
  cov _ _ := ()
  weights := w

/-- The earlier event-time estimand is the target of this special case. -/
theorem asStudy_target :
    (S.asStudy w).target =
      w.expect (fun g ↦ effect D (some g.val) (S.target_pos g) (g.val + lag)) := rfl

/-- With a zero regression and unit weights the original event-time contrasts are recovered. -/
theorem asStudy_contrast :
    (S.asStudy w).contrast 0 1 = w.expect S.contrast := by
  apply congrArg w.expect
  funext g
  exact Comparison.single_raw (D := D) (S.window g) (S.target_pos g) (S.control_pos g) (fun _ ↦ ())

end EventStudy

end MathEconLib.Examples.Econometrics.StaggeredDiD
