/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Macroeconomics.LeontiefValuation
public import MathEconLib.Optimization.BudgetedLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An attained robust price for a change of supplier

Both plans face the same realized resource prices p − a z, with fractional
shocks z under a common budget. For a physical markdown take 0 ≤ a ≤ p.
A lower price erodes the value of saved inputs. Signed exposures also let
a rival technology use more of some resources. The fee is paid once.
-/

@[expose] public section

namespace MathEconLibExamples.Leontief

open Matrix MathEconLib.BudgetedLoss

variable {I R : Type*} [Fintype I] [DecidableEq I] [Fintype R]
  {A T : Matrix I I ℝ} {G : ℝ}

/-- Maximum markdown times the exact quantity saved along each supply chain. -/
noncomputable def exposure (A T : Matrix I I ℝ) (B : Matrix R I ℝ) (a : R → ℝ)
    (d : I → ℝ) (r : R) : ℝ :=
  a r * ((B * (1 - A)⁻¹) *ᵥ ((A - T) *ᵥ ((1 - T)⁻¹ *ᵥ d))) r

/-- Realized expenditure reduction, after paying the acquisition fee. -/
noncomputable def netSaving (A T : Matrix I I ℝ) (B : Matrix R I ℝ) (p a : R → ℝ)
    (d : I → ℝ) (F : ℝ) (z : R → ℝ) : ℝ :=
  let q := fun r ↦ p r - a r * z r
  bill A B q d - (bill T B q d + F)

/-- The common price shock acts on the difference in input requirements. -/
theorem net_identity (hu : IsUnit (1 - A)) (hv : IsUnit (1 - T))
    (B : Matrix R I ℝ) (p a : R → ℝ) (d : I → ℝ) (F : ℝ) (z : R → ℝ) :
    netSaving A T B p a d F z =
      savingValue A T B p d - (∑ r, exposure A T B a d r * z r) - F := by
  unfold netSaving
  dsimp only
  rw [← sub_sub, bill_change hu hv, savingValue, savingValue, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  unfold exposure
  ring

/-- One feasible shock and one dual threshold match for every possible fee.
The robust price is attained and distinguishes strict gain from break-even. -/
theorem robust_price (hu : IsUnit (1 - A)) (hv : IsUnit (1 - T))
    (B : Matrix R I ℝ) (p a : R → ℝ) (d : I → ℝ) (hg : 0 ≤ G) :
    let w := exposure A T B a d
    ∃ (z : R → ℝ) (t : ℝ), Allowed G z ∧ 0 ≤ t ∧ (t = 0 ∨ ∃ r, t = w r) ∧
      ∀ F : ℝ, let P := savingValue A T B p d - bound w G t
        netSaving A T B p a d F z = P - F ∧
        (∀ y, Allowed G y → P - F ≤ netSaving A T B p a d F y) ∧
        ((∀ y, Allowed G y → 0 ≤ netSaving A T B p a d F y) ↔ F ≤ P) ∧
        ((∀ y, Allowed G y → 0 < netSaving A T B p a d F y) ↔ F < P) := by
  intro w
  obtain ⟨z, t, hz, ht, hc, he⟩ := strong w hg
  refine ⟨z, t, hz, ht, hc, ?_⟩
  intro F P
  have eq : netSaving A T B p a d F z = P - F := by
    rw [net_identity hu hv]
    exact congrArg (fun s ↦ savingValue A T B p d - s - F) he
  have lb (y : R → ℝ) (hy : Allowed G y) : P - F ≤ netSaving A T B p a d F y := by
    rw [net_identity hu hv]
    exact sub_le_sub (sub_le_sub le_rfl (weak w hy ht)) le_rfl
  refine ⟨eq, lb, ⟨fun h ↦ ?_, fun h y hy ↦ (sub_nonneg.mpr h).trans (lb y hy)⟩,
    ⟨fun h ↦ ?_, fun h y hy ↦ (sub_pos.mpr h).trans_le (lb y hy)⟩⟩
  · exact sub_nonneg.mp (eq ▸ h z hz)
  · exact sub_pos.mp (eq ▸ h z hz)

/-- A single finite threshold certificate replaces all price scenarios. -/
theorem acquisition_iff (hu : IsUnit (1 - A)) (hv : IsUnit (1 - T))
    (B : Matrix R I ℝ) (p a : R → ℝ) (d : I → ℝ) (hg : 0 ≤ G) (F : ℝ) :
    let w := exposure A T B a d
    (∀ z, Allowed G z → 0 ≤ netSaving A T B p a d F z) ↔
      ∃ t, 0 ≤ t ∧ (t = 0 ∨ ∃ r, t = w r) ∧ bound w G t ≤ savingValue A T B p d - F := by
  intro w
  rw [← robust_iff w hg]
  apply forall_congr'
  intro z
  apply imp_congr_right
  intro _
  rw [net_identity hu hv, sub_nonneg, le_sub_comm]

end MathEconLibExamples.Leontief
