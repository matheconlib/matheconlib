/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib

/-!
# Public one-step law tests

Pin the interface through the library umbrella. In the concrete client, changes in the
public history change the chosen actions while the successor state stays fixed.
-/

@[expose] public noncomputable section

open MathEconLib.GameTheory.Stochastic MathEconLib.Probability

namespace MathEconLibTest.GameTheory.Stochastic.PublicStepLaw

section Pins

variable {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type*} [∀ s i, Fintype (A s i)]
variable (G : Game A) (σ : Profile A) (h : History A) (s : S)

example : FinDist (JointAction A s × S) := G.publicStepLaw σ h s

example (f : JointAction A s × S → ℝ) :
    (G.publicStepLaw σ h s).expect f =
      (jointLaw σ h s).expect (fun a ↦ (G.transition s a).expect fun s' ↦ f (a, s')) :=
  G.expect_publicStepLaw σ h s f

example [DecidableEq (JointAction A s)] :
    (G.publicStepLaw σ h s).map Prod.fst = jointLaw σ h s :=
  G.map_fst_publicStepLaw σ h s

end Pins

private abbrev Action (s i : Fin 2) := Fin (s.val + i.val + 2)

private def low (s : Fin 2) : JointAction Action s := fun _ ↦ ⟨0, by omega⟩

private def high (s : Fin 2) : JointAction Action s := fun _ ↦ ⟨1, by omega⟩

private def game : Game Action where
  transition _ _ := FinDist.pure 1
  stageGame _ := { payoff := fun _ _ ↦ 0 }

private def profile : Profile Action := fun i h s ↦
  FinDist.pure ((if h.isEmpty then low s else high s) i)

private def actionAndState (x : JointAction Action 1 × Fin 2) : ℝ :=
  (x.1 0).val + x.2.val

example : (game.publicStepLaw profile [] 1).expect actionAndState = 1 := by
  rw [game.expect_publicStepLaw]
  norm_num [jointLaw, profile, FinDist.productD_pure, game, FinDist.expect_pure,
    actionAndState, low]

example : (game.publicStepLaw profile [⟨1, low 1⟩] 1).expect actionAndState = 2 := by
  rw [game.expect_publicStepLaw]
  norm_num [jointLaw, profile, FinDist.productD_pure, game, FinDist.expect_pure,
    actionAndState, high]

end MathEconLibTest.GameTheory.Stochastic.PublicStepLaw
