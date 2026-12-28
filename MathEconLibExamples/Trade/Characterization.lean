/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Trade.Resistance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# What bilateral flows identify

Four-cell comparisons eliminate origin and destination factors. For positive
data they characterize the gravity restriction for a specified kernel. With
fixed margins, two kernels give the same fitted flows iff they differ by
positive origin and destination multipliers. The result concerns exact fit.
-/
@[expose] public section
namespace MathEconLib.Examples.Trade
variable {I J : Type*} {X Y K H : I → J → ℝ}

/-- Each two-by-two rectangle matches the kernel's cross-products after clearing denominators. -/
def Tetrads (X K : I → J → ℝ) : Prop :=
  ∀ i i' j j', X i j * X i' j' * K i j' * K i' j =
    X i j' * X i' j * K i j * K i' j'

theorem gravity_iff_tetrads (hx : ∀ i j, 0 < X i j) (hk : ∀ i j, 0 < K i j)
    (i₀ : I) (j₀ : J) : Gravity X K ↔ Tetrads X K :=
  ⟨fun h => h.tetrad, gravity_of_tetrad_pos hx hk i₀ j₀⟩

theorem Gravity.changeKernel (hx : Gravity X K) :
    Gravity X H ↔ Gravity H K := by
  obtain ⟨u, v, hu, hv, hx⟩ := hx
  constructor
  · rintro ⟨s, t, hs, ht, hh⟩
    refine ⟨fun i => u i / s i, fun j => v j / t j,
      fun i => div_pos (hu i) (hs i), fun j => div_pos (hv j) (ht j), ?_⟩
    intro i j
    have hp := (hh i j).symm.trans (hx i j)
    have := hs i
    have := ht j
    dsimp
    field_simp
    linear_combination hp
  · rintro ⟨s, t, hs, ht, hh⟩
    refine ⟨fun i => u i / s i, fun j => v j / t j,
      fun i => div_pos (hu i) (hs i), fun j => div_pos (hv j) (ht j), ?_⟩
    intro i j
    rw [hx, hh]
    have := hs i
    have := ht j
    field_simp

variable [Fintype I] [Fintype J]

/-- Exact observational equivalence for fits with common revenue and expenditure
totals. The proof permits structural zeros and does not estimate the factors. -/
theorem equal_flows_iff (hx : Gravity X K) (hy : Gravity Y H)
    (hh : ∀ i j, 0 ≤ H i j)
    (hr : ∀ i, (∑ j, X i j) = ∑ j, Y i j) (hc : ∀ j, (∑ i, X i j) = ∑ i, Y i j) :
    X = Y ↔ Gravity H K := by
  rw [← hx.changeKernel]
  exact ⟨fun e => e.symm ▸ hy, fun h => h.unique hy hh hr hc⟩

theorem structural_iff_tetrads {R : I → ℝ} {E : J → ℝ} {W : ℝ}
    (hr : ∀ i, 0 < R i) (he : ∀ j, 0 < E j) (hw : 0 < W)
    (hx : ∀ i j, 0 < X i j) (hk : ∀ i j, 0 < K i j) (i₀ : I) (j₀ : J) :
    (∃ (O : I → ℝ) (D : J → ℝ), (∀ i, 0 < O i) ∧ (∀ j, 0 < D j) ∧
      X = structuralFlows R E W K O D ∧ Resistance R E W K O D) ↔
      Tetrads X K ∧ Margins X R E := by
  rw [← gravity_margins_iff_resistance hr he hw, gravity_iff_tetrads hx hk i₀ j₀]

end MathEconLib.Examples.Trade
