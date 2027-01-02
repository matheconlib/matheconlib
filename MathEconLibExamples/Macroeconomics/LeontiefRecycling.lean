/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Macroeconomics.LeontiefRobust
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Interacting upgrades in a two-stage process

Solvent production consumes a units of solvent per unit made. Finishing
uses b units per unit of final product. Only solvent production consumes
the priced primary resource. A solvent-free finish removes the benefit
of also eliminating internal solvent use.
-/

@[expose] public section

namespace MathEconLibExamples.Leontief.Recycling

open Matrix

/-- Row zero records solvent demand. Row one has no intermediate uses. -/
noncomputable def process (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a else b) else 0

/-- Unit price for the single primary input and one unit of finished demand. -/
noncomputable def cost (a b : ℝ) : ℝ :=
  bill (process a b) (Matrix.of fun (_ : Unit) (j : Fin 2) ↦ if j = 0 then 1 else 0)
    (fun _ ↦ 1) (fun i ↦ if i = 0 then 0 else 1)

private theorem evaluate {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hw : 4 * a + b < 4) (he : x = a * x + b) : cost a b = x := by
  have hn : ∀ i j, 0 ≤ process a b i j := by
    intro i j
    simp only [process, of_apply]
    split_ifs <;> first | assumption | exact le_rfl
  have hp : Productive (process a b) := by
    refine ⟨fun i ↦ if i = 0 then 4 else 1, ?_, ?_⟩
    · intro i
      dsimp only
      split <;> norm_num
    · intro i
      fin_cases i <;> norm_num [process, mulVec, dotProduct, Fin.sum_univ_two]
      linarith
  let y : Fin 2 → ℝ := fun i ↦ if i = 0 then x else 1
  have hy := (output_iff hn hp y (fun i ↦ if i = 0 then 0 else 1)).mp (by
    ext i
    fin_cases i <;> norm_num [y, process, mulVec, dotProduct, Fin.sum_univ_two]
    linarith)
  unfold cost bill
  simp only [← mulVec_mulVec, ← hy]
  simp [y, mulVec, dotProduct, Fin.sum_univ_two]

/-- The two separate cuts save one and two units. Together they save only two. -/
theorem overlapping_savings :
    let old := cost (1 / 2) 1
    old = 2 ∧ old - cost 0 1 = 1 ∧ old - cost (1 / 2) 0 = 2 ∧
      old - cost 0 0 < (old - cost 0 1) + (old - cost (1 / 2) 0) := by
  dsimp only
  rw [evaluate (a := 1 / 2) (b := 1) (x := 2) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num),
      evaluate (a := 0) (b := 1) (x := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      evaluate (a := 1 / 2) (b := 0) (x := 0) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num),
      evaluate (a := 0) (b := 0) (x := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- At nominal unit price, full possible markdown and half a shock unit,
the solvent-free option has an attained break-even fee of one. -/
theorem fractional_budget (F : ℝ) :
    let gain := netSaving (process (1 / 2) 1) (process (1 / 2) 0)
      (Matrix.of fun (_ : Unit) (j : Fin 2) ↦ if j = 0 then 1 else 0)
      (fun _ ↦ 1) (fun _ ↦ 1) (fun i ↦ if i = 0 then 0 else 1) F
    IsLeast {v | ∃ z, MathEconLib.BudgetedLoss.Allowed (1 / 2) z ∧ v = gain z} (1 - F) := by
  intro gain
  have h (z : Unit → ℝ) : gain z = (1 - z ()) * 2 - F := by
    have h₁ := evaluate (a := 1 / 2) (b := 1) (x := 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have h₂ := evaluate (a := 1 / 2) (b := 0) (x := 0) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    simp only [gain, netSaving, cost, bill, Fintype.sum_unique, one_mul] at h₁ h₂ ⊢
    rw [h₁, h₂]
    ring
  constructor
  · refine ⟨fun _ ↦ 1 / 2, ?_, ?_⟩
    · norm_num [MathEconLib.BudgetedLoss.Allowed, Set.mem_Icc]
    · rw [h]
      ring
  · rintro v ⟨z, hz, rfl⟩
    have hu := hz.2
    simp at hu
    rw [h]
    linarith

end MathEconLibExamples.Leontief.Recycling
