/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

import MathEconLibExamples.GameTheory.BayesCorrelated

/-!
# Off-support decision rows

Use the two-state decision problem to change a single normalized recommendation row. A null
signal profile preserves the statewise law. A zero-prior state preserves the ex-ante law even
when the statewise law changes.
-/

noncomputable section

-- The modified decision rows are local test fixtures.
set_option linter.privateModule false

open MathEconLib.GameTheory.BayesCorrelated MathEconLib.Probability
open MathEconLibExamples.GameTheory.BayesCorrelated
open MathEconLibExamples.GameTheory.BayesCorrelated.Decision

namespace MathEconLibTest.GameTheory.BayesCorrelated.Null

private def replaceRow (ω₀ : Bool) (t₀ : Unit → Bool) (row : FinDist (Unit → Fin 3))
    (ω : Bool) (t : Unit → Bool) : FinDist (Unit → Fin 3) :=
  if ω = ω₀ ∧ t = t₀ then row else recommend 0 ω t

example :
    let t : Unit → Bool := fun _ ↦ true
    (FinDist.uniform : FinDist Bool) false = 1 / 2 ∧
      OriginalSignal.signals false t = 0 ∧ OriginalSignal.signals true t = 1 := by
  norm_num [OriginalSignal.signals, funext_iff]

example (row : FinDist (Unit → Fin 3)) :
    exAnteLaw FinDist.uniform OriginalSignal.signals (replaceRow false (fun _ ↦ true) row) =
      exAnteLaw FinDist.uniform OriginalSignal.signals (recommend 0) := by
  unfold exAnteLaw
  refine congrArg (FinDist.jointLaw FinDist.uniform) (funext fun ω ↦ ?_)
  apply FinDist.jointLaw_congr_on_support
  intro t ht
  have hne : ¬ (ω = false ∧ t = fun _ ↦ true) := by
    rintro ⟨rfl, rfl⟩
    norm_num [OriginalSignal.signals, funext_iff] at ht
  simp [replaceRow, hne]

example (row : FinDist (Unit → Fin 3)) :
    exAnteLaw (FinDist.pure false) signals (replaceRow true (fun _ ↦ false) row) =
      exAnteLaw (FinDist.pure false) signals (recommend 0) := by
  unfold exAnteLaw
  apply FinDist.jointLaw_congr_on_support
  intro ω hω
  cases ω with
  | false => congr 1
  | true => simp at hω

-- At the right state's supported signal, replacing B by C raises the statewise mass on C to one.
example :
    let t : Unit → Bool := fun _ ↦ false
    let c : Unit → Fin 3 := fun _ ↦ 2
    (FinDist.pure false : FinDist Bool) true = 0 ∧
      signals true t * recommend 0 true t c = 0 ∧
      signals true t * replaceRow true t (FinDist.pure c) true t c = 1 := by
  norm_num [signals, recommend, replaceRow, funext_iff]

end MathEconLibTest.GameTheory.BayesCorrelated.Null
