/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import MathEconLib


/-!
# A machine that can be started once

The machine is stopped (`false`) or running (`true`). Its owner can wait or start it while it is
stopped, and has a single action once it runs, so the action type depends on the state. A stage
pays one if the machine is already running. Starting it pays nothing until the next stage.
-/

@[expose] public noncomputable section

open MathEconLib.Probability MathEconLib.GameTheory MathEconLib.GameTheory.Stochastic

namespace MathEconLibTest.GameTheory.Stochastic

universe u v w

/-! ### Signature pins -/

example {I : Type u} {S : Type v} (A : S → I → Type w) (s : S) :
    JointAction A s = ∀ i, A s i := rfl

example : ∀ {I : Type u} {S : Type v} [Fintype S] {A : S → I → Type w},
    (∀ s, JointAction A s → FinDist S) → (∀ s, StrategicGame I (A s) ℝ) → Game A :=
  @Game.mk

/-! ### The machine -/

/-- Two actions while stopped, one while running. -/
abbrev Actions (running : Bool) (_ : Unit) := Fin (bif running then 1 else 2)

/-- Action one starts a stopped machine. A running machine keeps running. -/
def machine : Game Actions where
  transition s a := FinDist.pure (s || decide ((a ()).val = 1))
  stageGame s := ⟨fun _ _ ↦ if s then 1 else 0⟩

example : machine.transition false (fun _ ↦ (1 : Fin 2)) = FinDist.pure true := rfl

example : machine.transition false (fun _ ↦ (0 : Fin 2)) = FinDist.pure false := rfl

example (a : JointAction Actions false) : (machine.stageGame false).payoff () a = 0 := rfl

example (a : JointAction Actions true) : machine.transition true a = FinDist.pure true := rfl

example (a : JointAction Actions true) : (machine.stageGame true).payoff () a = 1 := rfl

end MathEconLibTest.GameTheory.Stochastic
