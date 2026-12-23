/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib

/-!
# Public redundant-signal interface

Import only the library umbrella, so a missing public export cannot be supplied by a
test or example. These checks pin the general signatures of the six public
declarations of `MathEconLib.ContractTheory.HiddenAction.RedundantSignal`:
`jointSignal`, `expect_jointSignal`, `agentUtility_jointSignal`,
`jointSignal_savings`, `jointSignal_strict_savings_iff`, and
`exists_redundantSignal_replacement`.
-/

@[expose] public noncomputable section

open MathEconLib.Probability MathEconLib.Decision MathEconLib.ContractTheory.HiddenAction

namespace MathEconLibTest.ContractTheory.RedundantSignalPublicImport

variable {A X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable (P : A → FinDist X) (Q : X → FinDist Y)

/-- The joint observation law is a finite distribution on output-signal pairs. -/
example (a : A) : FinDist (X × Y) :=
  jointSignal P Q a

/-- Evaluating a joint payment is iterated expectation over rows. -/
example (a : A) (w : X × Y → ℝ) :
    (jointSignal P Q a).expect w =
      (P a).expect (fun x ↦ (Q x).expect (w ∘ Prod.mk x)) :=
  expect_jointSignal P Q a w

/-- One row replacement preserves the whole utility function over efforts. -/
example {u : ℝ → ℝ} {I : Set ℝ} {w : X × Y → ℝ} {t : X → ℝ} (c : A → ℝ)
    (ht : ∀ x, IsCertaintyEquivalent u I (Q x) (w ∘ Prod.mk x) (t x)) :
    agentUtility P u c t = agentUtility (jointSignal P Q) u c w :=
  agentUtility_jointSignal P Q c ht

/-- Expected savings are the expected row wage reduction. -/
example (a : A) (w : X × Y → ℝ) (t : X → ℝ) :
    (jointSignal P Q a).expect w - (P a).expect t =
      (P a).expect (fun x ↦ (Q x).expect (w ∘ Prod.mk x) - t x) :=
  jointSignal_savings P Q a w t

/-- The strict-savings characterization. -/
example {w : X × Y → ℝ} {t : X → ℝ} (a : A)
    (hle : ∀ x, t x ≤ (Q x).expect (w ∘ Prod.mk x)) :
    (P a).expect t < (jointSignal P Q a).expect w ↔
      ∃ x, 0 < (P a).pmf x ∧ t x < (Q x).expect (w ∘ Prod.mk x) :=
  jointSignal_strict_savings_iff P Q a hle

/-- A feasible output-only replacement wage exists. -/
example {u : ℝ → ℝ} {I : Set ℝ} {w : X × Y → ℝ} (c : A → ℝ) (hI : Convex ℝ I)
    (hu : ContinuousOn u I) (hra : LotteryRiskAverse u I) (hm : StrictMonoOn u I)
    (hw : ∀ x y, 0 < (Q x).pmf y → w (x, y) ∈ I) :
    ∃ t : X → ℝ, (∀ x, IsCertaintyEquivalent u I (Q x) (w ∘ Prod.mk x) (t x)) ∧
      (∀ x, t x ≤ (Q x).expect (w ∘ Prod.mk x)) ∧
      ∀ a, (EffortIC P u c t a ↔ EffortIC (jointSignal P Q) u c w a) ∧
        (∀ outside, Participates P u c outside t a ↔
          Participates (jointSignal P Q) u c outside w a) ∧
        (P a).expect t ≤ (jointSignal P Q a).expect w :=
  exists_redundantSignal_replacement P Q c hI hu hra hm hw

end MathEconLibTest.ContractTheory.RedundantSignalPublicImport
