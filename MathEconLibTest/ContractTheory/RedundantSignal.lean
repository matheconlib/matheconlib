/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-!
# Regression tests for redundant wage signals

A fair signal pays 1 or 9 at high output and a constant 4 at low output.
Under square-root utility, paying 4 everywhere preserves utility even when effort
switches the entire support. Only high output produces savings.
-/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.Decision MathEconLib.ContractTheory.HiddenAction

universe uA uX uY

noncomputable example : ∀ {A : Type uA} {X : Type uX} {Y : Type uY} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y],
    (A → FinDist X) → (X → FinDist Y) → A → FinDist (X × Y) :=
  @jointSignal.{uA, uX, uY}

example : ∀ {A : Type uA} {X : Type uX} {Y : Type uY} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (P : A → FinDist X) (Q : X → FinDist Y) (a : A)
    (w : X × Y → ℝ),
    (jointSignal P Q a).expect w = (P a).expect (fun x ↦ (Q x).expect (w ∘ Prod.mk x)) :=
  @expect_jointSignal.{uA, uX, uY}

example : ∀ {A : Type uA} {X : Type uX} {Y : Type uY} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (P : A → FinDist X) (Q : X → FinDist Y)
    {u : ℝ → ℝ} {I : Set ℝ} {w : X × Y → ℝ} {t : X → ℝ} (c : A → ℝ),
    (∀ x, IsCertaintyEquivalent u I (Q x) (w ∘ Prod.mk x) (t x)) →
    agentUtility P u c t = agentUtility (jointSignal P Q) u c w :=
  @agentUtility_jointSignal.{uA, uX, uY}

example : ∀ {A : Type uA} {X : Type uX} {Y : Type uY} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (P : A → FinDist X) (Q : X → FinDist Y) (a : A)
    (w : X × Y → ℝ) (t : X → ℝ),
    (jointSignal P Q a).expect w - (P a).expect t =
      (P a).expect (fun x ↦ (Q x).expect (w ∘ Prod.mk x) - t x) :=
  @jointSignal_savings.{uA, uX, uY}

example : ∀ {A : Type uA} {X : Type uX} {Y : Type uY} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (P : A → FinDist X) (Q : X → FinDist Y)
    {w : X × Y → ℝ} {t : X → ℝ} (a : A),
    (∀ x, t x ≤ (Q x).expect (w ∘ Prod.mk x)) →
    ((P a).expect t < (jointSignal P Q a).expect w ↔
      ∃ x, 0 < (P a).pmf x ∧ t x < (Q x).expect (w ∘ Prod.mk x)) :=
  @jointSignal_strict_savings_iff.{uA, uX, uY}

example : ∀ {A : Type uA} {X : Type uX} {Y : Type uY} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (P : A → FinDist X) (Q : X → FinDist Y)
    {u : ℝ → ℝ} {I : Set ℝ} {w : X × Y → ℝ} (c : A → ℝ),
    Convex ℝ I → ContinuousOn u I → LotteryRiskAverse u I → StrictMonoOn u I →
    (∀ x y, 0 < (Q x).pmf y → w (x, y) ∈ I) →
    ∃ t : X → ℝ, (∀ x, IsCertaintyEquivalent u I (Q x) (w ∘ Prod.mk x) (t x)) ∧
      (∀ x, t x ≤ (Q x).expect (w ∘ Prod.mk x)) ∧
      ∀ a, (EffortIC P u c t a ↔ EffortIC (jointSignal P Q) u c w a) ∧
        (∀ outside, Participates P u c outside t a ↔
          Participates (jointSignal P Q) u c outside w a) ∧
        (P a).expect t ≤ (jointSignal P Q a).expect w :=
  @exists_redundantSignal_replacement.{uA, uX, uY}

namespace RedundantSignalTest

private noncomputable def output (a : Bool) : FinDist Bool := FinDist.pure a

private noncomputable def signal (_ : Bool) : FinDist Bool := FinDist.uniform

private noncomputable def wage (z : Bool × Bool) : ℝ :=
  if z.1 then (if z.2 then 9 else 1) else 4

private theorem rows (x : Bool) :
    IsCertaintyEquivalent Real.sqrt (Set.Ici 0) (signal x) (wage ∘ Prod.mk x) 4 := by
  have h4 : Real.sqrt 4 = 2 := (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).2
    (by norm_num)
  have h9 : Real.sqrt 9 = 3 := (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).2
    (by norm_num)
  cases x <;> norm_num [IsCertaintyEquivalent, signal, wage, FinDist.expect_eq_sum,
    Fintype.sum_bool, FinDist.uniform_pmf, h4, h9]

example (c : Bool → ℝ) :
    agentUtility output Real.sqrt c (fun _ ↦ 4) =
      agentUtility (jointSignal output signal) Real.sqrt c wage :=
  agentUtility_jointSignal output signal c (t := fun _ ↦ 4) rows

example (a : Bool) :
    (jointSignal output signal a).expect wage - (output a).expect (fun _ ↦ (4 : ℝ)) =
      if a then 1 else 0 := by
  rw [jointSignal_savings, output, FinDist.expect_pure]
  cases a <;> norm_num [signal, wage, FinDist.expect_eq_sum, Fintype.sum_bool,
    FinDist.uniform_pmf]

private theorem rowWage (x : Bool) :
    (signal x).expect (wage ∘ Prod.mk x) = if x then 5 else 4 := by
  cases x <;> norm_num [signal, wage, FinDist.expect_eq_sum, Fintype.sum_bool, FinDist.uniform_pmf]

private theorem hle (x : Bool) : (4 : ℝ) ≤ (signal x).expect (wage ∘ Prod.mk x) := by
  rw [rowWage]
  cases x <;> norm_num

example (a : Bool) :
    (output a).expect (fun _ ↦ (4 : ℝ)) < (jointSignal output signal a).expect wage ↔ a = true := by
  rw [jointSignal_strict_savings_iff output signal (w := wage) (t := fun _ ↦ 4) a hle]
  cases a
  · simp only [Bool.false_eq_true, iff_false]
    rintro ⟨x, hx, hp⟩
    cases x
    · norm_num [rowWage] at hp
    · rw [output, FinDist.pure_pmf_of_ne (by decide : false ≠ true)] at hx
      exact (lt_irrefl _ hx).elim
  · constructor
    · intro _
      rfl
    · intro _
      refine ⟨true, ?_, ?_⟩
      · norm_num [output, FinDist.pure_pmf_self]
      · norm_num [rowWage]

end RedundantSignalTest
