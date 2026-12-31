/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLibExamples.DynamicProgramming.ReversibleNetwork
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Two disconnected reversible pairs, a nonreversible stationary cycle, and
a zero-mass state demonstrate the exact scope of the network certificates. -/

namespace MathEconLibTest.ReversibleNetwork

open MathEconLib.Probability
open MathEconLibExamples.ReversibleNetwork
open scoped BigOperators

public noncomputable section

def pairNext (i : Fin 4) : Fin 4 :=
  if i = 0 then 1 else if i = 1 then 0 else if i = 2 then 3 else 2

def pairLaw : FinDist (Fin 4) := FinDist.uniform

def pairKernel (i : Fin 4) : FinDist (Fin 4) := FinDist.pure (pairNext i)

def pairPotential (i : Fin 4) : ℝ := if i.val < 2 then 0 else 1

theorem pair_balanced : Balanced pairLaw pairKernel := by
  intro i j
  simp only [conductance, pairLaw, pairKernel, FinDist.uniform_pmf, FinDist.pure_pmf,
    Fintype.card_fin]
  fin_cases i <;> fin_cases j <;> norm_num [pairNext]

theorem pair_zero : dirichlet pairLaw pairKernel pairPotential pairPotential = 0 := by
  apply (zero_iff_edges pairLaw pairKernel pairPotential).mpr
  intro i j h
  simp only [PositiveEdge, conductance, pairLaw, pairKernel, FinDist.uniform_pmf,
    FinDist.pure_pmf, Fintype.card_fin] at h
  fin_cases i <;> fin_cases j <;> norm_num [pairNext, pairPotential] at h
  all_goals norm_num [pairNext, pairPotential]

theorem pair_not_constant : pairPotential 0 ≠ pairPotential 2 := by
  norm_num [pairPotential]

theorem pair_harmonic : ∀ i, 0 < pairLaw.pmf i → (pairKernel i).expect pairPotential =
    pairPotential i :=
  (zero_iff_harmonic pairLaw pairKernel pair_balanced pairPotential).mp pair_zero

def cycleNext (i : Fin 3) : Fin 3 :=
  if i = 0 then 1 else if i = 1 then 2 else 0

def cycleLaw : FinDist (Fin 3) := FinDist.uniform

def cycleKernel (i : Fin 3) : FinDist (Fin 3) := FinDist.pure (cycleNext i)

theorem cycle_stationary : FinDist.finMixture cycleLaw cycleKernel = cycleLaw := by
  apply Subtype.ext
  funext j
  change (∑ i, cycleLaw.pmf i * (cycleKernel i).pmf j) = cycleLaw.pmf j
  simp only [cycleLaw, cycleKernel, FinDist.uniform_pmf, FinDist.pure_pmf, Fintype.card_fin,
    Fin.sum_univ_succ]
  fin_cases j <;> norm_num [cycleNext]

theorem cycle_not_balanced : ¬ Balanced cycleLaw cycleKernel := by
  intro h
  have he := h 0 1
  norm_num [conductance, cycleLaw, cycleKernel, FinDist.uniform_pmf, FinDist.pure_pmf,
    Fintype.card_fin, cycleNext] at he

theorem cycle_not_selfAdjoint :
    ¬ ∀ u v : Fin 3 → ℝ, continuationPair cycleLaw cycleKernel u v =
      continuationPair cycleLaw cycleKernel v u := by
  intro h
  exact cycle_not_balanced ((balanced_iff_selfAdjoint cycleLaw cycleKernel).mpr h)

def zeroLaw : FinDist (Fin 2) := FinDist.pure 0

def zeroKernel (_ : Fin 2) : FinDist (Fin 2) := FinDist.pure 0

def zeroPotential (i : Fin 2) : ℝ := if i = 0 then 0 else 1

theorem zeroLaw_balanced : Balanced zeroLaw zeroKernel := by
  intro i j
  simp only [conductance, zeroLaw, zeroKernel, FinDist.pure_pmf]
  fin_cases i <;> fin_cases j <;> norm_num

theorem zeroLaw_energy : dirichlet zeroLaw zeroKernel zeroPotential zeroPotential = 0 := by
  apply (zero_iff_edges zeroLaw zeroKernel zeroPotential).mpr
  intro i j h
  simp only [PositiveEdge, conductance, zeroLaw, zeroKernel, FinDist.pure_pmf] at h
  fin_cases i <;> fin_cases j <;> norm_num [zeroPotential] at h
  rfl

theorem off_support_not_harmonic : (zeroKernel 1).expect zeroPotential ≠ zeroPotential 1 := by
  rw [zeroKernel, FinDist.expect_pure]
  norm_num [zeroPotential]

end
end MathEconLibTest.ReversibleNetwork
