/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import MathEconLibTest.GameTheory.Stochastic.Machine


/-!
# Histories and strategies

`startAt k` waits until `k` stages are complete and then starts the machine, so it depends on the
history.
-/

@[expose] public noncomputable section

open MathEconLib.Probability MathEconLib.GameTheory MathEconLib.GameTheory.Stochastic

namespace MathEconLibTest.GameTheory.Stochastic

universe u v w

/-! ### Signature pins -/

section Pins

variable {I : Type u} {S : Type v} {A : S → I → Type w}

example : History A = List (Σ s, JointAction A s) := rfl

variable [∀ s i, Fintype (A s i)]

example (i : I) : Strategy A i = (History A → (s : S) → FinDist (A s i)) := rfl

example : Profile A = ∀ i, Strategy A i := rfl

variable [DecidableEq I]

example [Fintype I] (σ : Profile A) (h : History A) (s : S) :
    jointLaw σ h s = FinDist.productD (fun i ↦ σ i h s) := rfl

example (σ τ : Profile A) (i : I) :
    (∀ j, j ≠ i → τ j = σ j) ↔ ∃ ρ : Strategy A i, τ = Function.update σ i ρ :=
  deviation_iff σ τ i

/-- Without randomization, the joint action is the one the players choose. -/
theorem jointLaw_pure [Fintype I] [∀ s i, DecidableEq (A s i)]
    (f : ∀ i, History A → (s : S) → A s i) (h : History A) (s : S) :
    jointLaw (fun i h s ↦ FinDist.pure (f i h s)) h s = FinDist.pure (fun i ↦ f i h s) :=
  FinDist.productD_pure _

end Pins

/-- The action of `startAt k`. Once the machine runs there is only one action. -/
def startAct (k : ℕ) (h : History Actions) : (s : Bool) → Actions s ()
  | false => if k ≤ h.length then (1 : Fin 2) else (0 : Fin 2)
  | true => (0 : Fin 1)

/-- Start the machine at the first stage from date `k` on at which it is stopped. -/
def startAt (k : ℕ) : Profile Actions := fun _ h s ↦ FinDist.pure (startAct k h s)

theorem jointLaw_startAt (k : ℕ) (h : History Actions) (s : Bool) :
    jointLaw (startAt k) h s = FinDist.pure (fun _ ↦ startAct k h s) :=
  jointLaw_pure (fun _ ↦ startAct k) h s

/-- At the first stage, `startAt 1` waits. -/
example : jointLaw (startAt 1) [] false =
    FinDist.pure (fun _ ↦ (0 : Fin 2)) := jointLaw_startAt _ _ _

/-- After one completed stage of waiting, `startAt 1` starts the machine. -/
example : jointLaw (startAt 1) [⟨false, fun _ ↦ (0 : Fin 2)⟩] false =
    FinDist.pure (fun _ ↦ (1 : Fin 2)) := jointLaw_startAt _ _ _

end MathEconLibTest.GameTheory.Stochastic
