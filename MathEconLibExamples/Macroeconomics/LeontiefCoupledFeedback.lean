/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Macroeconomics.LeontiefSavings
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.NormNum

/-!
# Coupled Leontief feedback through a smaller system

A productive nonnegative technology A is perturbed by nonnegative factors
U and V. All feedback between the perturbed input channels is carried by
the matrix V (1 - A)⁻¹ U. Productivity in the industry space is equivalent
to productivity in this channel space, with no rank or irreducibility
assumption. The proof transports nonnegative demand feasibility, then uses
the signed output equation for the exact inverse formula.

This is the nonnegative finite-dimensional version of the Woodbury
matrix identity and the associated positive-system feedback test. For
one channel the feedback matrix has sole entry h Lⱼᵢ, consistent with
the separate single-input result in LeontiefFeedback.
-/

@[expose] public section

namespace MathEconLibExamples.Leontief

open Matrix

variable {I K : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ}

/-- Channel-space requirements induced by the original production network. -/
noncomputable def feedbackGain (A : Matrix I I ℝ) (U : Matrix I K ℝ)
    (V : Matrix K I ℝ) : Matrix K K ℝ := V * (1 - A)⁻¹ * U

theorem feedbackGain_nonneg (ha : ∀ i j, 0 ≤ A i j) (hp : Productive A)
    (U : Matrix I K ℝ) (V : Matrix K I ℝ)
    (hu : ∀ i k, 0 ≤ U i k) (hv : ∀ k i, 0 ≤ V k i) :
    ∀ k l, 0 ≤ feedbackGain A U V k l := by
  have hn := ((inverse_iff ha).mp hp).2
  intro k l
  rw [feedbackGain, Matrix.mul_apply]
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hv k j) (hn j i)) (hu i l)

variable [Fintype K]

omit [Fintype I] [DecidableEq I] in
theorem feedback_update_nonneg (ha : ∀ i j, 0 ≤ A i j)
    (U : Matrix I K ℝ) (V : Matrix K I ℝ)
    (hu : ∀ i k, 0 ≤ U i k) (hv : ∀ k i, 0 ≤ V k i) :
    ∀ i j, 0 ≤ (A + U * V) i j :=
  fun i j ↦ add_nonneg (ha i j) (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hu i k) (hv k j))

/-- A signed feedback balance lifts to a full production balance, preserving
the actual channel vector. No sign assumptions on the demand or channel
vector are needed for this algebraic step. -/
theorem feedback_lift (ha : ∀ i j, 0 ≤ A i j) (hp : Productive A)
    (U : Matrix I K ℝ) (V : Matrix K I ℝ) (d : I → ℝ) (z : K → ℝ)
    (hz : z = feedbackGain A U V *ᵥ z + V *ᵥ ((1 - A)⁻¹ *ᵥ d)) :
    let x := (1 - A)⁻¹ *ᵥ (d + U *ᵥ z)
    V *ᵥ x = z ∧ x = (A + U * V) *ᵥ x + d := by
  intro x
  have hvx : V *ᵥ x = z := by
    simpa only [x, mulVec_add, mulVec_mulVec, feedbackGain, add_comm, Matrix.mul_assoc] using
      hz.symm
  refine ⟨hvx, ?_⟩
  have he := (output_iff ha hp x (d + U *ᵥ z)).mpr rfl
  rw [add_mulVec, ← mulVec_mulVec, hvx]
  simpa only [add_assoc, add_comm, add_left_comm] using he

/-- Nonnegative finite-rank feedback is productive exactly when its smaller
channel-space gain is productive. No irreducibility, nonzero channel or
full-rank factor assumptions are required. -/
theorem feedback_productive_iff (ha : ∀ i j, 0 ≤ A i j) (hp : Productive A)
    (U : Matrix I K ℝ) (V : Matrix K I ℝ)
    (hu : ∀ i k, 0 ≤ U i k) (hv : ∀ k i, 0 ≤ V k i) :
    Productive (A + U * V) ↔ Productive (feedbackGain A U V) := by
  have ht := feedback_update_nonneg ha U V hu hv
  have hg := feedbackGain_nonneg ha hp U V hu hv
  have hn := ((inverse_iff ha).mp hp).2
  constructor
  · intro hT
    apply (demand_iff hg).mpr
    intro g hg0
    obtain ⟨x, hx, he⟩ := (demand_iff ht).mp hT (U *ᵥ g) (requirements_nonneg hu hg0)
    let z := V *ᵥ x + g
    have hbase : x = A *ᵥ x + U *ᵥ z := by
      simp only [z, mulVec_add, mulVec_mulVec, ← add_assoc]
      simpa only [add_mulVec] using he
    have hx' := (output_iff ha hp x (U *ᵥ z)).mp hbase
    refine ⟨z, add_nonneg (requirements_nonneg hv hx) hg0, ?_⟩
    calc
      z = V *ᵥ x + g := rfl
      _ = V *ᵥ ((1 - A)⁻¹ *ᵥ (U *ᵥ z)) + g :=
        congrArg (fun y ↦ V *ᵥ y + g) hx'
      _ = feedbackGain A U V *ᵥ z + g := by
        rw [feedbackGain, mulVec_mulVec, mulVec_mulVec]
  · intro hpG
    apply (demand_iff ht).mpr
    intro d hd
    obtain ⟨z, hz0, hz⟩ := (demand_iff hg).mp hpG
      (V *ᵥ ((1 - A)⁻¹ *ᵥ d)) (requirements_nonneg hv (requirements_nonneg hn hd))
    let x := (1 - A)⁻¹ *ᵥ (d + U *ᵥ z)
    refine ⟨x, requirements_nonneg hn (add_nonneg hd (requirements_nonneg hu hz0)), ?_⟩
    exact (feedback_lift ha hp U V d z hz).2

variable [DecidableEq K]

/-- The reduced feedback inverse determines exact output for all signed
demands, not merely a sufficient comparison bound. -/
theorem feedback_output (ha : ∀ i j, 0 ≤ A i j) (hp : Productive A)
    (U : Matrix I K ℝ) (V : Matrix K I ℝ)
    (hu : ∀ i k, 0 ≤ U i k) (hv : ∀ k i, 0 ≤ V k i)
    (hpG : Productive (feedbackGain A U V)) (d : I → ℝ) :
    (1 - (A + U * V))⁻¹ *ᵥ d =
      (1 - A)⁻¹ *ᵥ d + (1 - A)⁻¹ *ᵥ
        (U *ᵥ ((1 - feedbackGain A U V)⁻¹ *ᵥ (V *ᵥ ((1 - A)⁻¹ *ᵥ d)))) := by
  have ht := feedback_update_nonneg ha U V hu hv
  have hg := feedbackGain_nonneg ha hp U V hu hv
  have hpT := (feedback_productive_iff ha hp U V hu hv).mpr hpG
  let z := (1 - feedbackGain A U V)⁻¹ *ᵥ (V *ᵥ ((1 - A)⁻¹ *ᵥ d))
  have hz := (output_iff hg hpG z (V *ᵥ ((1 - A)⁻¹ *ᵥ d))).mpr rfl
  let x := (1 - A)⁻¹ *ᵥ (d + U *ᵥ z)
  have hx : x = (A + U * V) *ᵥ x + d := (feedback_lift ha hp U V d z hz).2
  have he := (output_iff ht hpT x d).mp hx
  rw [← he]
  simp only [x, z, mulVec_add]

/-- Woodbury feedback formula in native matrices. -/
theorem feedback_inverse (ha : ∀ i j, 0 ≤ A i j) (hp : Productive A)
    (U : Matrix I K ℝ) (V : Matrix K I ℝ)
    (hu : ∀ i k, 0 ≤ U i k) (hv : ∀ k i, 0 ≤ V k i)
    (hpG : Productive (feedbackGain A U V)) :
    (1 - (A + U * V))⁻¹ = (1 - A)⁻¹ +
      (1 - A)⁻¹ * U * (1 - feedbackGain A U V)⁻¹ * V * (1 - A)⁻¹ := by
  ext i j
  have h := congrFun (feedback_output ha hp U V hu hv hpG (Pi.single j 1)) i
  simp only [mulVec_mulVec] at h
  simpa only [mulVec_single_one, col_apply, Pi.add_apply, Matrix.add_apply, Matrix.mul_assoc]
    using h

/-- Two individually sustainable one-way links can jointly form a closed
unit feedback cycle, so independent shock checks do not compose. -/
theorem separate_shocks_not_joint :
    Productive (Matrix.single false true (1 : ℝ)) ∧
    Productive (Matrix.single true false (1 : ℝ)) ∧
    ¬ Productive (Matrix.single false true (1 : ℝ) + Matrix.single true false 1) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun i : Bool ↦ if i then 1 else 2, ?_, ?_⟩
    all_goals intro i; cases i <;> norm_num [Matrix.single, mulVec, dotProduct]
  · refine ⟨fun i : Bool ↦ if i then 2 else 1, ?_, ?_⟩
    all_goals intro i; cases i <;> norm_num [Matrix.single, mulVec, dotProduct]
  · rintro ⟨w, hw, hs⟩
    have h0 := hs false
    have h1 := hs true
    norm_num [Matrix.single, mulVec, dotProduct] at h0 h1
    exact (not_lt_of_ge h0.le) h1

end MathEconLibExamples.Leontief
