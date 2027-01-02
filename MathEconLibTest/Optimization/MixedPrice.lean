/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-! Public interface for finite price tests and contract changes. -/

set_option linter.privateModule false

open MathEconLib.Optimization.FiniteLP MathEconLib.Optimization.ContractChange

variable {I R J : Type*} [Fintype I] [Fintype R] [Fintype J]
variable {A : Matrix R I ℝ} {S : Matrix J I ℝ}
variable {b b' p p' : R → ℝ} {d d' q q' : J → ℝ} {c x y : I → ℝ}

example : Matrix R I ℝ → Matrix J I ℝ → (I → ℝ) → (I → ℝ) →
    (R → ℝ) → (R → ℝ) → (J → ℝ) → (J → ℝ) → Prop := GlobalQuote
example : Matrix R I ℝ → Matrix J I ℝ → (I → ℝ) → (I → ℝ) →
    (R → ℝ) → (R → ℝ) → (J → ℝ) → (J → ℝ) → Prop := PassesProbes

example (h : GlobalQuote A S c x b p d q)
    (hx : Balanced A b S d x) : PassesProbes A S c x b p d q :=
  GlobalQuote.probes h hx

example (h : PassesProbes A S c x b p d q) :
    Supports A S c p q ∧ dotProduct c x = dotProduct b p + dotProduct d q :=
  PassesProbes.certificate h

example (hp : Supports A S c p q) (he : dotProduct c x = dotProduct b p + dotProduct d q) :
    GlobalQuote A S c x b p d q :=
  Supports.globalQuote hp he

example (hp : Supports A S c p q) (hx : Balanced A b S d x)
    (he : dotProduct c x = dotProduct b p + dotProduct d q) :
    PassesProbes A S c x b p d q :=
  Supports.passesProbes hp hx he

example (hx : Balanced A b S d x) :
    GlobalQuote A S c x b p d q ↔ PassesProbes A S c x b p d q :=
  globalQuote_iff_probes hx

example (hx : Balanced A b S d x)
    (hb : ∃ M, ∀ y, Balanced A b S d y → dotProduct c y ≤ M) :
    ∃ y p q, Balanced A b S d y ∧ GlobalQuote A S c y b p d q :=
  exists_globalQuote hx hb

example (hx : Balanced A b S d x) :
    (∀ z, Balanced A b S d z → dotProduct c z ≤ dotProduct c x) ↔
      ∃ p q, PassesProbes A S c x b p d q :=
  optimal_iff_exists_probes hx

example {b' : R → ℝ} {d' : J → ℝ} {y : I → ℝ}
    (hp : PassesProbes A S c x b p d q) (hy : Balanced A b' S d' y) :
    dotProduct c y - dotProduct c x =
      (dotProduct b' p + dotProduct d' q) - (dotProduct b p + dotProduct d q) ↔
    PassesProbes A S c y b' p d' q :=
  exact_gain_iff_probes hp hy

example (hx : Balanced A b S d x) (hy : Balanced A b' S d' y)
    (hp : PassesProbes A S c x b p d q) (hp' : PassesProbes A S c y b' p' d' q') :
    (dotProduct b' p' + dotProduct d' q') - (dotProduct b p' + dotProduct d q') ≤
        dotProduct c y - dotProduct c x ∧
    dotProduct c y - dotProduct c x ≤
        (dotProduct b' p + dotProduct d' q) - (dotProduct b p + dotProduct d q) :=
  gain_bounds hx hy hp hp'

example (hx : Balanced A b S d x) (hy : Balanced A b' S d' y)
    (hp : PassesProbes A S c x b p d q) (hp' : PassesProbes A S c y b' p d' q)
    (fee : ℝ) :
    (∃ z, Balanced A b' S d' z ∧ fee + dotProduct c x ≤ dotProduct c z) ↔
      fee ≤ (dotProduct b' p + dotProduct d' q) - (dotProduct b p + dotProduct d q) :=
  fee_iff hx hy hp hp' fee

/- Releasing one mandatory unit of costly service is worth exactly one.
Capacity is free, and the delivery price is negative. -/
namespace ContractChangeTest

private def tech : Matrix Unit Unit ℝ := fun _ _ ↦ 1

private theorem feasible (a : ℝ) (ha : 0 ≤ a) :
    Balanced tech (fun _ ↦ a) tech (fun _ ↦ a) (fun _ ↦ a) := by
  simp [MathEconLib.Optimization.FiniteLP.Balanced, MathEconLib.Optimization.FiniteLP.Feasible,
    tech, Matrix.mulVec, dotProduct, ha]

private theorem passes (a : ℝ) :
    PassesProbes tech tech (fun _ ↦ -1) (fun _ ↦ a)
      (fun _ ↦ a) 0 (fun _ ↦ a) (fun _ ↦ -1) := by
  simp [PassesProbes, tech, Matrix.mulVec, dotProduct]

example (fee : ℝ) :
    (∃ z, Balanced tech (fun _ ↦ 0) tech (fun _ ↦ 0) z ∧
      fee + dotProduct (fun _ ↦ -1) (fun _ : Unit ↦ 1) ≤ dotProduct (fun _ ↦ -1) z) ↔
      fee ≤ 1 := by
  simpa [dotProduct] using
    fee_iff (feasible 1 zero_le_one) (feasible 0 le_rfl) (passes 1) (passes 0) fee

end ContractChangeTest
