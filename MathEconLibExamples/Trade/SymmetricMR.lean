/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module
public import MathEconLibExamples.Trade.Scaling
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Common inward and outward multilateral resistance

With symmetric costs and balanced trade, transposition preserves the unique
flow table. Its diagonal then pins down the common positive resistance index.
-/
@[expose] public section
noncomputable section
namespace MathEconLib.Examples.Trade
open scoped BigOperators
/-- Symmetric positive trade costs admit unique equal inward and outward
resistances, in powered units. The positive world normalization is arbitrary. -/
theorem existsUnique_symmetric_resistance {I : Type*} [Fintype I] [Nonempty I]
    {Y : I → ℝ} {W : ℝ} {K : I → I → ℝ}
    (hy : ∀ i, 0 < Y i) (hw : 0 < W) (hk : ∀ i j, 0 < K i j)
    (hs : ∀ i j, K i j = K j i) :
    ∃! D : I → ℝ, (∀ i, 0 < D i) ∧ Resistance Y Y W K D D := by
  classical
  obtain ⟨X, hg, hm⟩ := exists_gravity_margins hy hy hk rfl
  obtain ⟨u, v, hu, hv, hx⟩ := hg
  have hg : Gravity X K := ⟨u, v, hu, hv, hx⟩
  have hgt : Gravity (fun i j => X j i) K :=
    ⟨v, u, hv, hu, fun i j => by change X j i = _; rw [hx, ← hs i j]; ring⟩
  have sym : X = fun i j => X j i := hg.unique hgt (fun i j => (hk i j).le)
    (fun i => (hm.1 i).trans (hm.2 i).symm)
    (fun j => (hm.2 j).trans (hm.1 j).symm)
  have cross (i j : I) : u i * v j = u j * v i := by
    have h := congrArg (fun Z : I → I → ℝ => Z i j) sym
    rw [hx, hx, ← hs i j] at h
    exact (mul_right_cancel₀ (hk i j).ne') h
  let x (i : I) := Real.sqrt (u i * v i)
  have xp (i : I) : 0 < x i := Real.sqrt_pos.2 (mul_pos (hu i) (hv i))
  have xsq (i : I) : x i * x i = u i * v i := by
    exact Real.mul_self_sqrt (mul_pos (hu i) (hv i)).le
  have xx (i j : I) : x i * x j = u i * v j := by
    have hc := cross i j
    have hh : (x i * x j) ^ 2 = (u i * v j) ^ 2 := by
      calc
        _ = (x i * x i) * (x j * x j) := by ring
        _ = (u i * v i) * (u j * v j) := by rw [xsq, xsq]
        _ = (u i * v j) * (u j * v i) := by ring
        _ = (u i * v j) ^ 2 := by rw [← hc]; ring
    have hp := mul_pos (xp i) (xp j)
    have hq := mul_pos (hu i) (hv j)
    nlinarith
  let D (i : I) := Y i / (Real.sqrt W * x i)
  have sw : 0 < Real.sqrt W := Real.sqrt_pos.2 hw
  have ss : Real.sqrt W * Real.sqrt W = W := Real.mul_self_sqrt hw.le
  have dp (i : I) : 0 < D i := div_pos (hy i) (mul_pos sw (xp i))
  have flow : structuralFlows Y Y W K D D = X := by
    funext i j
    rw [hx, ← xx]
    dsimp [structuralFlows, D]
    field_simp [(hy i).ne', (hy j).ne', (xp i).ne', (xp j).ne', hw.ne', sw.ne']
    rw [pow_two, ss]
  have dr : Resistance Y Y W K D D :=
    (margins_iff_resistance hy hy dp dp).mp (flow.symm ▸ hm)
  refine ⟨D, ⟨dp, dr⟩, ?_⟩
  rintro D' ⟨dp', dr'⟩
  have eqflow : structuralFlows Y Y W K D' D' = structuralFlows Y Y W K D D := by
    apply (structural_gravity hy hy hw dp' dp' K).unique
      (structural_gravity hy hy hw dp dp K) (fun i j => (hk i j).le)
    · intro i
      exact ((margins_iff_resistance hy hy dp' dp').mpr dr').1 i |>.trans
        (((margins_iff_resistance hy hy dp dp).mpr dr).1 i).symm
    · intro j
      exact ((margins_iff_resistance hy hy dp' dp').mpr dr').2 j |>.trans
        (((margins_iff_resistance hy hy dp dp).mpr dr).2 j).symm
  funext i
  have h := congrArg (fun Z : I → I → ℝ => Z i i) eqflow
  dsimp [structuralFlows] at h
  have hd := dp i
  have hd' := dp' i
  have hY := hy i
  have hK := hk i i
  field_simp [hd.ne', hd'.ne', hw.ne'] at h
  nlinarith
end MathEconLib.Examples.Trade
