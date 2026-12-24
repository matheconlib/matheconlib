/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib

/-!
# Repeated games

A repeated game is a stochastic game with one state. The players face the same strategic game at
every stage.
-/

@[expose] public noncomputable section

open MathEconLib.Probability MathEconLib.GameTheory MathEconLib.GameTheory.Stochastic

namespace MathEconLibTest.GameTheory.Stochastic

universe u v

variable {I : Type u} {B : I → Type v}

/-- Play the strategic game `g` at every stage. Players and actions do not have to be finite. -/
def repeated (g : StrategicGame I B ℝ) : Game (fun _ : Unit ↦ B) where
  transition _ _ := FinDist.pure ()
  stageGame _ := g

example (g : StrategicGame I B ℝ) (a : ∀ i, B i) :
    (repeated g).transition () a = FinDist.pure () := rfl

example (g : StrategicGame I B ℝ) (i : I) (a : ∀ i, B i) :
    ((repeated g).stageGame ()).payoff i a = g.payoff i a := rfl

end MathEconLibTest.GameTheory.Stochastic
