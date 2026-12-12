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

/-- The revealing signal is true only in the right state. Changing its row in the left state
preserves every statewise signal–recommendation weight. -/
private lemma null_signal_statewise (row : FinDist (Unit → Fin 3)) (ω : Bool)
    (t : Unit → Bool) (a : Unit → Fin 3) :
    OriginalSignal.signals ω t * replaceRow false (fun _ ↦ true) row ω t a =
      OriginalSignal.signals ω t * recommend 0 ω t a := by
  by_cases h : ω = false ∧ t = fun _ ↦ true
  · obtain ⟨rfl, rfl⟩ := h
    norm_num [OriginalSignal.signals, funext_iff]
  · simp [replaceRow, h]

example :
    let t : Unit → Bool := fun _ ↦ true
    (FinDist.uniform : FinDist Bool) false = 1 / 2 ∧
      OriginalSignal.signals false t = 0 ∧ OriginalSignal.signals true t = 1 := by
  norm_num [OriginalSignal.signals, funext_iff]

example (row : FinDist (Unit → Fin 3)) :
    exAnteLaw FinDist.uniform OriginalSignal.signals (replaceRow false (fun _ ↦ true) row) =
      exAnteLaw FinDist.uniform OriginalSignal.signals (recommend 0) := by
  apply FinDist.ext
  rintro ⟨ω, t, a⟩
  simp only [FinDist.pmf_eq_coe, exAnteLaw_apply, mul_assoc, null_signal_statewise]

example (row : FinDist (Unit → Fin 3)) :
    exAnteLaw (FinDist.pure false) signals (replaceRow true (fun _ ↦ false) row) =
      exAnteLaw (FinDist.pure false) signals (recommend 0) := by
  apply FinDist.ext
  rintro ⟨ω, t, a⟩
  cases ω <;> simp [replaceRow]

-- At the right state's supported signal, replacing B by C raises the statewise mass on C to one.
example :
    let t : Unit → Bool := fun _ ↦ false
    let c : Unit → Fin 3 := fun _ ↦ 2
    (FinDist.pure false : FinDist Bool) true = 0 ∧
      signals true t * recommend 0 true t c = 0 ∧
      signals true t * replaceRow true t (FinDist.pure c) true t c = 1 := by
  norm_num [signals, recommend, replaceRow, funext_iff]

end MathEconLibTest.GameTheory.BayesCorrelated.Null
