/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLibExamples.Trade.AndersonVanWincoop
public import MathEconLibExamples.Trade.CountingMeasureBridge
public import MathEconLibTest.Spatial.Gravity.FiniteTrade

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Fixed-margin clients of the counting-measure bridge

The positive kernel admits a unique sales table. For the closed-route benchmark,
an existing fit fixes the sales table even though the kernel has zeros.
-/

public section

open MathEconLib.Examples.Trade MathEconLib.Spatial.Gravity MeasureTheory

namespace MathEconLibTest.Trade.CountingMeasureBridge

private def unitKernel : TradeKernel (Fin 2) (Fin 3) :=
  ⟨fun _ _ ↦ 1, fun _ _ ↦ zero_le_one, measurable_of_finite _⟩

example : ∃! X, ∃ p P,
    TradeEquations .count .count unitKernel 1 p P ![2, 4] ![1, 2, 3] X := by
  have hY (i : Fin 2) : 0 < (![2, 4] : Fin 2 → ℝ) i := by fin_cases i <;> norm_num
  have hE (j : Fin 3) : 0 < (![1, 2, 3] : Fin 3 → ℝ) j := by fin_cases j <;> norm_num
  have hK (i : Fin 2) (j : Fin 3) : 0 < unitKernel i j := zero_lt_one
  have hbal : (∑ i, (![2, 4] : Fin 2 → ℝ) i) = ∑ j, (![1, 2, 3] : Fin 3 → ℝ) j := by
    norm_num [Fin.sum_univ_two, Fin.sum_univ_three]
  obtain ⟨X, hX, hUnique⟩ := existsUnique_gravity_table hY hE hK hbal
  have hbridge {X : Fin 2 → Fin 3 → ℝ} :=
    exists_tradeEquations_count_iff_gravity_and_margins
      (K := unitKernel) (X := X) one_ne_zero hY hE
  exact ⟨X, hbridge.mpr hX, fun Z hZ ↦ hUnique Z (hbridge.mp hZ)⟩

open MathEconLibTest.Spatial.Gravity.FiniteTrade in
example : ∃! X, ∃ p P,
    TradeEquations .count .count closedRoutes 1 p P ![2, 4] ![2, 1, 3] X := by
  have hY (i : Fin 2) : 0 < (![2, 4] : Fin 2 → ℝ) i := by fin_cases i <;> norm_num
  have hE (j : Fin 3) : 0 < (![2, 1, 3] : Fin 3 → ℝ) j := by fin_cases j <;> norm_num
  let X₀ : Fin 2 → Fin 3 → ℝ := ![![1, 1, 0], ![1, 0, 3]]
  have hX₀ : ∃ p P, TradeEquations .count .count closedRoutes 1 p P ![2, 4] ![2, 1, 3] X₀ :=
    ⟨![1, 2], ![1 / 2, 1, 1], two_origins_three_destinations⟩
  have hbridge {X : Fin 2 → Fin 3 → ℝ} :=
    exists_tradeEquations_count_iff_gravity_and_margins
      (K := closedRoutes) (X := X) one_ne_zero hY hE
  obtain ⟨hfit₀, hm₀⟩ := hbridge.mp hX₀
  refine ⟨X₀, hX₀, fun X hX ↦ ?_⟩
  obtain ⟨hfit, hm⟩ := hbridge.mp hX
  exact hfit.unique hfit₀ closedRoutes.nonneg
    (fun i ↦ (hm.1 i).trans (hm₀.1 i).symm)
    (fun j ↦ (hm.2 j).trans (hm₀.2 j).symm)

private noncomputable def avwKernel {I : Type*} [Fintype I] [MeasurableSpace I]
    [MeasurableSingletonClass I] (σ : ℝ) (τ : I → I → ℝ) (hτ : ∀ i j, 0 < τ i j) :
    TradeKernel I I :=
  ⟨AVW.kernel σ τ, fun i j ↦ (Real.rpow_pos_of_pos (hτ i j) _).le, measurable_of_finite _⟩

example {I : Type*} [Fintype I] [Nonempty I] [MeasurableSpace I] [MeasurableSingletonClass I]
    {Y P : I → ℝ} {τ : I → I → ℝ} {σ : ℝ} (hy : ∀ i, 0 < Y i)
    (hτ : ∀ i j, 0 < τ i j) (hσ : 1 < σ) (hP : AVW.Equilibrium Y τ σ P) :
    ∃ p P', TradeEquations .count .count (avwKernel σ τ hτ) (σ - 1) p P' Y Y
      (AVW.trade Y τ σ P) :=
  (exists_tradeEquations_count_iff_gravity_and_margins
    (sub_ne_zero.mpr hσ.ne') hy hy).mpr (hP.clears hy hτ)

end MathEconLibTest.Trade.CountingMeasureBridge
