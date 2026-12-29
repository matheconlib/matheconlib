/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

import MathEconLibExamples.Econometrics.SyntheticDiD.Adoption
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# A constructed 2006 adoption block

This artificial population has a never-adopting donor, a 2007 donor and a 2006
treated unit. Untreated outcomes are additive and adoption adds two units.
The example is an arithmetic and design test, with no claim about empirical data.
-/

set_option linter.privateModule false

open MathEconLib.Probability
open MathEconLib.Examples.Econometrics
open SyntheticDiD

namespace MathEconLibTest.Econometrics.SyntheticDiDAdoption

noncomputable section

private def cohort : Fin 3 → Option ℤ := ![none, some 2007, some 2006]

private def potential (h : Option ℤ) (t : ℤ) (i : Fin 3) : ℝ :=
  (i.val : ℝ) + (t : ℝ) + match h with
    | none => 0
    | some g => if g ≤ t then 2 else 0

private def population : StaggeredDiD.Panel (Fin 3) where
  law := FinDist.uniform
  cohort := cohort
  observed t i := potential (cohort i) t i
  potential := potential

private def block : Adoption.Block population (Fin 2) Unit (Fin 3) Unit where
  donor c := c.castSucc
  treated _ := 2
  pre := ![2003, 2004, 2005]
  post _ := 2006
  g := 2006
  a := 0
  cohort _ := rfl
  before b := by fin_cases b <;> norm_num
  after _ := by norm_num
  eligible c t := by fin_cases c <;> norm_num [population, cohort, StaggeredDiD.Comparison.notYet]

private theorem consistent : block.Consistent := by
  intro u t
  rfl

private theorem limitedAnticipation : block.LimitedAnticipation := by
  intro u t hs
  fin_cases u <;> fin_cases t <;>
    norm_num [block, Adoption.Block.unit, Adoption.Block.date, population, cohort,
      potential, StaggeredDiD.Comparison.notYet] at *

private theorem never_additive : block.neverBlock =
    additive (fun u ↦ ((block.unit u).val : ℝ)) (fun t ↦ (block.date t : ℝ)) := by
  funext u t
  simp only [Adoption.Block.neverBlock, population, potential, additive, add_zero]

/-- Both donor types and all three pre dates yield exact recovery for arbitrary simplex weights. -/
theorem recovers_two (ω : FinDist (Fin 2)) (l : FinDist (Fin 3)) :
    contrast ω (FinDist.pure ()) l (FinDist.pure ()) block.observedBlock = 2 := by
  have h := block.weighted_recovers_iff ω (FinDist.pure ()) l (FinDist.pure ())
    consistent limitedAnticipation
  have hz : contrast ω (FinDist.pure ()) l (FinDist.pure ()) block.neverBlock = 0 := by
    rw [never_additive, contrast_additive]
  have he := h.mpr hz
  simpa [Adoption.Block.ownEffect, block, population, potential, FinDist.expect_pure] using he

/-- A one-period allowance makes the 2007 donor ineligible at the 2006 follow-up. -/
example : StaggeredDiD.Comparison.notYet 2006 1 (some 2007) = false := by decide

/-- The same allowance invalidates the last pre date for the 2006 target. -/
example : ¬ ((2005 : ℤ) + (1 : ℕ) < 2006) := by norm_num

end
end MathEconLibTest.Econometrics.SyntheticDiDAdoption
