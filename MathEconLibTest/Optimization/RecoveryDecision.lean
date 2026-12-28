/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib

/-!
# RecoveryDecision public API and application
-/

public section

open MathEconLib.Optimization.RecoveryDecision

namespace MathEconLibTest.Optimization.RecoveryDecision

open MathEconLib.Probability

variable {Ω : Type*} [Fintype Ω]

example (d : FinDist Ω) (g : Ω → ℝ) :
    IsGreatest (Set.range fun a : Bool ↦ d.expect (fun w ↦ if a then g w else 0))
      (max 0 (d.expect g)) := fixed_optimum d g

example (d : FinDist Ω) (g : Ω → ℝ) :
    IsGreatest (Set.range fun a : Ω → Bool ↦ d.expect (fun w ↦ if a w then g w else 0))
      (d.expect (fun w ↦ max 0 (g w))) := informed_optimum d g

/-- A sure gain of five leaves no room for a positive fee. -/
theorem certain_gain (fee : ℝ) :
    max 0 ((FinDist.pure true).expect (fun _ ↦ (5 : ℝ))) ≤
      (FinDist.pure true).expect (fun _ ↦ max 0 (5 : ℝ)) - fee ↔ fee ≤ 0 := by
  rw [study_iff (FinDist.pure true) (fun _ ↦ 5) fee]
  norm_num [FinDist.expect_pure]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.trans (by norm_num), h⟩⟩

example (d : FinDist Ω) (g : Ω → ℝ) :
    d.expect (fun w ↦ max 0 (g w)) - max 0 (d.expect g) =
      min (d.expect (fun w ↦ max 0 (g w))) (d.expect (fun w ↦ max 0 (-g w))) :=
  information_value d g

end MathEconLibTest.Optimization.RecoveryDecision
