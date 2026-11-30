/-
Copyright (c) 2026 Arthur Freitas Ramos, David Barros Hulak,
Ruy Jose Guerra Barretto de Queiroz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy Jose Guerra Barretto de Queiroz
-/
module

public import MathEconLib.Mechanism
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Rochet cyclic monotonicity checks

The public umbrella exposes Rochet's characterization for one agent and for the library's
dominant-strategy incentive compatibility, with no finiteness, nonemptiness or measurability
hypotheses. Two negative controls show that pairwise monotonicity does not imply implementability:
the two-good, three-type control of issue #221, run through a complete one-buyer direct mechanism,
and a three-type, three-outcome example from the standalone formalization. A posted price on a
real type space checks that the theorem applies without any finiteness instance.
-/

@[expose] public section

open MathEconLib MathEconLib.Mechanism MathEconLib.Mechanism.DirectMechanism

namespace MathEconLibTest.Mechanism.CyclicMonotonicity

section Signatures

variable {I : Type*} {T : I → Type*} {O : Type*} [DecidableEq I]

example {α : Type*} (w : α → α → ℝ) :
    HasNoNegativeCycle w ↔ ∃ φ : α → ℝ, ∀ s t, φ t - φ s ≤ w s t :=
  hasNoNegativeCycle_iff_exists_potential

example {S X : Type*} (v : S → X → ℝ) (f : S → X) :
    (∃ p : S → ℝ, ∀ t s, v t (f s) - p s ≤ v t (f t) - p t) ↔ CyclicallyMonotone v f :=
  exists_payment_iff_cyclicallyMonotone v f

example (v : (i : I) → T i → O → ℝ) (f : Profile T → O) :
    (∃ τ : (i : I) → Profile T → ℝ, IsDSIC (.ofPrivate v) ⟨f, τ⟩) ↔
      SliceCyclicallyMonotone v f :=
  exists_isDSIC_iff_sliceCyclicallyMonotone v f

example (v : (i : I) → T i → O → ℝ) (f : Profile T → O) (h : SliceCyclicallyMonotone v f)
    (a : Profile T) : IsDSIC (.ofPrivate v) (rochet v f a) :=
  isDSIC_rochet h a

example (v : (i : I) → T i → O → ℝ) (M : DirectMechanism I T O)
    (hM : IsDSIC (.ofPrivate v) M) (a : Profile T)
    (h₀ : ∀ i (r : Profile T), M.payment i (Function.update r i (a i)) = 0) (i : I)
    (r : Profile T) : M.payment i r ≤ (rochet v M.outcome a).payment i r :=
  hM.payment_le_payment_rochet a h₀ i r

end Signatures

section TwoGoodControl

/-- Types of the one-buyer, two-good control in issue #221. -/
def twoGoodType : Fin 3 → ℝ × ℝ := ![(0, 0), (1, 0), (0, 1)]

/-- Quantities assigned to the three types of the issue #221 control. -/
def twoGoodQuantity : Fin 3 → ℝ × ℝ := ![(1, 0), (1, 1), (0, 0)]

/-- Linear value of a quantity bundle. -/
def twoGoodValue (t : Fin 3) (q : ℝ × ℝ) : ℝ :=
  (twoGoodType t).1 * q.1 + (twoGoodType t).2 * q.2

/-- Every two-cycle of the issue #221 control has weight zero. -/
theorem twoGood_two_cycle (s t : Fin 3) :
    misreportLoss twoGoodValue twoGoodQuantity s t +
      misreportLoss twoGoodValue twoGoodQuantity t s = 0 := by
  fin_cases s <;> fin_cases t <;>
    norm_num [misreportLoss, twoGoodValue, twoGoodType, twoGoodQuantity]

/-- The three-type cycle of the issue #221 control has weight `-1`. -/
theorem twoGood_three_cycle :
    walkWeight (misreportLoss twoGoodValue twoGoodQuantity) 0 [1, 2, 0] = -1 := by
  norm_num [walkWeight, misreportLoss, twoGoodValue, twoGoodType, twoGoodQuantity]

/-- The issue #221 control is not cyclically monotone. -/
theorem not_cyclicallyMonotone_twoGood :
    ¬ CyclicallyMonotone twoGoodValue twoGoodQuantity := by
  intro h
  have := h 0 [1, 2, 0] rfl
  rw [twoGood_three_cycle] at this
  norm_num at this

/-- The issue #221 control as a complete one-buyer direct mechanism: no transfers make it
dominant-strategy incentive compatible. -/
theorem not_exists_isDSIC_twoGood :
    ¬ ∃ τ : (i : Unit) → Profile (fun _ : Unit ↦ Fin 3) → ℝ,
      IsDSIC (QuasilinearEnvironment.ofPrivate (Θ := fun _ : Unit ↦ Fin 3)
        fun _ ↦ twoGoodValue) ⟨fun r ↦ twoGoodQuantity (r ()), τ⟩ := by
  intro hτ
  have h := (exists_isDSIC_iff_sliceCyclicallyMonotone _ _).1 hτ () fun _ ↦ 0
  simp only [Function.update_self] at h
  exact not_cyclicallyMonotone_twoGood h

end TwoGoodControl

section ThreeTypeExample

/-- Rows are true types and columns are outcomes: `[0,-2,1]`, `[1,0,-2]`, `[-2,1,0]`. -/
def threeTypeValue : Fin 3 → Fin 3 → ℝ := ![![0, -2, 1], ![1, 0, -2], ![-2, 1, 0]]

/-- Every two-cycle of the identity allocation has nonnegative weight. -/
theorem threeType_two_cycle (s t : Fin 3) :
    0 ≤ misreportLoss threeTypeValue id s t + misreportLoss threeTypeValue id t s := by
  fin_cases s <;> fin_cases t <;> norm_num [misreportLoss, threeTypeValue]

/-- The three-cycle of the identity allocation has weight `-3`. -/
theorem threeType_three_cycle :
    walkWeight (misreportLoss threeTypeValue id) 0 [1, 2, 0] = -3 := by
  norm_num [walkWeight, misreportLoss, threeTypeValue]

/-- Pairwise constraints hold, but no payments implement the identity allocation. -/
theorem not_exists_payment_threeType :
    ¬ ∃ p : Fin 3 → ℝ, ∀ t s,
      threeTypeValue t (id s) - p s ≤ threeTypeValue t (id t) - p t := by
  rw [exists_payment_iff_cyclicallyMonotone]
  intro h
  have := h 0 [1, 2, 0] rfl
  rw [threeType_three_cycle] at this
  norm_num at this

end ThreeTypeExample

section InfiniteTypes

/-- A buyer with real type `t` and linear value for a quantity. -/
def linearValue (t q : ℝ) : ℝ := t * q

/-- Sell one unit exactly to types at least `1`. -/
noncomputable def thresholdQuantity (t : ℝ) : ℝ := if 1 ≤ t then 1 else 0

/-- The threshold rule on the real type space is cyclically monotone, with no finiteness
instance in scope: the posted price `1` implements it. -/
theorem cyclicallyMonotone_threshold : CyclicallyMonotone linearValue thresholdQuantity := by
  rw [← exists_payment_iff_cyclicallyMonotone]
  refine ⟨thresholdQuantity, fun t s ↦ ?_⟩
  simp only [linearValue, thresholdQuantity]
  split_ifs <;> linarith

end InfiniteTypes

end MathEconLibTest.Mechanism.CyclicMonotonicity

end
