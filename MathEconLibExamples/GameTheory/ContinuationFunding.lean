/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin

/-!
# Funding partnerships with exit at renewal dates

Coalitions compare a fixed agreement to leaving at any renewal date. Cash flows
are in date-zero units. The contract promises a terminal bonus forfeited on exit,
split in fixed positive shares. Its cost is the largest cumulative shortfall per
unit share, clipped at zero. Compare with grants paid separately each season.
No borrowing constraint or renegotiation is modeled.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.ContinuationFunding

open Finset

variable {T C : Type*} [Fintype T] [Fintype C] [LinearOrder T]

/-- Present value of the outside option less the agreed payments from renewal onwards. -/
def gap (loss : T → C → ℝ) (u : T) (c : C) : ℝ :=
  ∑ t ∈ univ.filter (u ≤ ·), loss t c

/-- Every group prefers staying at every renewal, allowing indifference. -/
def Retains (loss : T → C → ℝ) (share : C → ℝ) (G : ℝ) : Prop :=
  0 ≤ G ∧ ∀ u c, gap loss u c ≤ G * share c

variable [Nonempty C] [Nonempty T]

/-- The largest positive cumulative claim per unit of the terminal award. -/
def reserve (loss : T → C → ℝ) (share : C → ℝ) : ℝ :=
  max 0 (univ.sup' univ_nonempty fun u =>
    univ.sup' univ_nonempty fun c => gap loss u c / share c)

/-- Sharp terminal bonus, under a fixed sharing rule. -/
theorem retains_iff (loss : T → C → ℝ) (share : C → ℝ) (hs : ∀ c, 0 < share c) (G : ℝ) :
    Retains loss share G ↔ reserve loss share ≤ G := by
  simp only [Retains, reserve, max_le_iff, sup'_le_iff, mem_univ, forall_const,
    div_le_iff₀ (hs _)]

/-- Grants that cover each season's shortfall without relying on later payments. -/
def annual (loss : T → C → ℝ) (share : C → ℝ) (t : T) : ℝ :=
  max 0 (univ.sup' univ_nonempty fun c => loss t c / share c)

omit [LinearOrder T] [Nonempty T] in
/-- The annual rule attains the minimum total cost for separate seasonal tests. -/
theorem annual_iff (loss : T → C → ℝ) (share : C → ℝ) (hs : ∀ c, 0 < share c) (B : ℝ) :
    (∃ g : T → ℝ, (∑ t, g t) ≤ B ∧ ∀ t, 0 ≤ g t ∧ ∀ c, loss t c ≤ g t * share c) ↔
      (∑ t, annual loss share t) ≤ B := by
  have h (t : T) (x : ℝ) : annual loss share t ≤ x ↔ 0 ≤ x ∧ ∀ c, loss t c ≤ x * share c := by
    simp only [annual, max_le_iff, sup'_le_iff, mem_univ, forall_const, div_le_iff₀ (hs _)]
  exact ⟨fun ⟨g, hg, hd⟩ => (sum_le_sum fun t _ => (h t _).mpr (hd t)).trans hg,
    fun hb => ⟨annual loss share, hb, fun t => (h t _).mp le_rfl⟩⟩

/-- Deferring seasonal grants to a credible terminal payment suffices. -/
theorem reserve_le_annual (loss : T → C → ℝ) (share : C → ℝ) (hs : ∀ c, 0 < share c) :
    reserve loss share ≤ ∑ t, annual loss share t := by
  apply (retains_iff loss share hs _).mp
  have hp (t : T) : 0 ≤ annual loss share t := le_max_left _ _
  refine ⟨sum_nonneg fun t _ => hp t, fun u c => ?_⟩
  calc
    gap loss u c ≤ ∑ t ∈ univ.filter (u ≤ ·), annual loss share t * share c := by
      apply sum_le_sum
      intro t _
      apply (div_le_iff₀ (hs c)).mp
      exact le_trans (le_sup' (fun j => loss t j / share j) (mem_univ c)) (le_max_right _ _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun t _ _ => hp t) (hs c).le

omit [LinearOrder T] [Nonempty T] in
/-- An upgrade financed separately costs at most the original annual program
exactly up to the present value of the seasonal grants it avoids. -/
theorem upgrade_iff (before after : T → C → ℝ) (share : C → ℝ)
    (hs : ∀ c, 0 < share c) (K : ℝ) :
    (∃ g : T → ℝ, K + (∑ t, g t) ≤ (∑ t, annual before share t) ∧
      ∀ t, 0 ≤ g t ∧ ∀ c, after t c ≤ g t * share c) ↔
      K ≤ ∑ t, (annual before share t - annual after share t) := by
  simp only [← le_sub_iff_add_le', annual_iff after share hs, sum_sub_distrib]
  constructor <;> intro h <;> linarith

/-- A first-season surplus cannot prevent a later exit. The reverse timing
lets the same partnership operate without a grant. -/
theorem timing (G : ℝ) :
    (Retains (fun t : Fin 2 => fun _ : Unit => if t = 0 then -100 else 100)
      (fun _ => 1) G ↔ 100 ≤ G) ∧
    Retains (fun t : Fin 2 => fun _ : Unit => if t = 0 then 100 else -100)
      (fun _ => 1) 0 := by
  norm_num [Retains, gap, sum_filter, Fin.sum_univ_two, Fin.forall_fin_two]
  intro h
  linarith

end MathEconLib.Examples.ContinuationFunding
