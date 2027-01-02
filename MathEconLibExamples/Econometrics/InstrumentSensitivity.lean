/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Econometrics.DualRepresentation
public import MathEconLib.Probability.FinDist.Expect
import MathEconLib.ForMathlib.Analysis.Convex.DotProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unconditional instrument moments and sensitivity

Take joint masses as the design. An unused instrument value contributes a zero row.
For a fixed dual representation the support function of a box gives the exact worst
error over that box. Attainment concerns moment perturbations, without a claim that
every perturbation comes from a constrained structural model.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.Econometrics.InstrumentSensitivity

open MathEconLib.Probability MathEconLib.Identification DualRepresentation Matrix Finset

variable {Ω Z D : Type*} [Fintype Ω] [Fintype Z] [Fintype D] [DecidableEq Z] [DecidableEq D]
  (p : FinDist Ω) (z : Ω → Z) (d : Ω → D)

/-- Unconditional instrument moments. -/
def moments (y : Ω → ℝ) (i : Z) : ℝ :=
  ∑ ω, if z ω = i then p ω * y ω else 0

/-- Joint masses of instruments and treatments. -/
def joint : Matrix Z D ℝ := fun i j ↦ moments p z (fun ω ↦ if d ω = j then 1 else 0) i

omit [Fintype Z] in
theorem unused (i : Z) (h : ∀ ω, z ω = i → p ω = 0) (y : Ω → ℝ) :
    moments p z y i = 0 := by
  refine sum_eq_zero fun ω _ ↦ ?_
  split_ifs with he
  · rw [h ω he, zero_mul]
  rfl

omit [Fintype Z] in
theorem joint_mul (b : D → ℝ) :
    joint p z d *ᵥ b = moments p z (b ∘ d) := by
  ext i
  simp only [mulVec, dotProduct, joint, moments, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ ↦ ?_
  by_cases he : z ω = i <;> simp [he, mul_ite, ite_mul]

theorem weighted (w : Z → ℝ) (y : Ω → ℝ) :
    total w (moments p z y) = p.expect (fun ω ↦ w (z ω) * y ω) := by
  simp only [total_apply, moments, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ ↦ ?_
  simp [mul_ite, mul_left_comm, smul_eq_mul]

theorem identified_weights (l : D → ℝ) (y : Ω → ℝ)
    (hf : ∃ b, moments p z (b ∘ d) = moments p z y)
    (hi : IsPointIdentified Set.univ (joint p z d).mulVecLin (total l) (moments p z y)) :
    ∃ w : Z → ℝ, w ᵥ* joint p z d = l ∧ ∀ b : D → ℝ,
      moments p z (b ∘ d) = moments p z y →
        p.expect (fun ω ↦ w (z ω) * y ω) = total l b := by
  have h : ∃ b, (joint p z d).mulVecLin b = moments p z y := by
    simpa only [mulVecLin_apply, joint_mul] using hf
  obtain ⟨w, hw⟩ := (instrument_identified_iff _ _ _ h).mp hi
  refine ⟨w, hw, fun b hb ↦ ?_⟩
  rw [← weighted, ← hb, ← joint_mul, ← hw]
  exact dotProduct_mulVec w _ b

omit [DecidableEq Z] in
theorem box_bound (w e r : Z → ℝ) (he : ∀ i, |e i| ≤ r i) :
    |total w e| ≤ ∑ i, |w i| * r i := by
  have hr : 0 ≤ r := fun i ↦ (abs_nonneg (e i)).trans (he i)
  have he' : e ∈ Set.Icc (-r) r :=
    ⟨fun i ↦ (abs_le.mp (he i)).1, fun i ↦ (abs_le.mp (he i)).2⟩
  have himage : w ⬝ᵥ e ∈ (fun x : Z → ℝ ↦ w ⬝ᵥ x) '' Set.Icc (-r) r := ⟨e, he', rfl⟩
  rw [image_dotProduct_Icc w r hr] at himage
  simpa only [total_apply, dotProduct] using abs_le.mpr (Set.mem_Icc.mp himage)

omit [DecidableEq Z] in
theorem box_attained (w r : Z → ℝ) (hr : ∀ i, 0 ≤ r i) :
    ∃ e : Z → ℝ, (∀ i, |e i| ≤ r i) ∧ total w e = ∑ i, |w i| * r i := by
  have hend : (∑ i, |w i| * r i) ∈ (fun e : Z → ℝ ↦ w ⬝ᵥ e) '' Set.Icc (-r) r := by
    rw [image_dotProduct_Icc w r hr]
    have hs : 0 ≤ ∑ i, |w i| * r i := sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (hr i)
    exact Set.mem_Icc.mpr ⟨(neg_nonpos.mpr hs).trans hs, le_rfl⟩
  obtain ⟨e, he, htotal⟩ := hend
  obtain ⟨hl, hu⟩ := Set.mem_Icc.mp he
  exact ⟨e, fun i ↦ abs_le.mpr ⟨hl i, hu i⟩, by simpa only [total_apply, dotProduct] using htotal⟩

theorem sensitivity (w : Z → ℝ) (l b : D → ℝ) (y : Ω → ℝ) (r : Z → ℝ)
    (hw : w ᵥ* joint p z d = l)
    (he : ∀ i, |moments p z y i - moments p z (b ∘ d) i| ≤ r i) :
    |p.expect (fun ω ↦ w (z ω) * y ω) - total l b| ≤ ∑ i, |w i| * r i := by
  have hb : total w (moments p z (b ∘ d)) = total l b := by
    rw [← joint_mul, ← hw]
    exact dotProduct_mulVec w _ b
  rw [← weighted, ← hb, ← map_sub]
  exact box_bound w _ r he

/-- The radius for symmetric exclusion is rescaled by the absolute first stage. -/
theorem wald_radius_iff (s m β r : ℝ) (hs : s ≠ 0) :
    |m / s - β| ≤ r / |s| ↔ |m - β * s| ≤ r := by
  rw [div_sub' hs, abs_div, div_le_div_iff_of_pos_right (abs_pos.mpr hs)]
  rw [mul_comm s]

/-- Arbitrary exclusions, including disconnected sets, are transported exactly. -/
theorem wald_image (s m : ℝ) (hs : s ≠ 0) (S : Set ℝ) :
    {β : ℝ | m - β * s ∈ S} = (fun e ↦ (m - e) / s) '' S := by
  ext β
  constructor
  · intro h
    exact ⟨m - β * s, h, by dsimp only; rw [sub_sub_cancel, mul_div_cancel_right₀ _ hs]⟩
  rintro ⟨e, he, rfl⟩
  simpa only [Set.mem_ofPred_eq, div_mul_cancel₀ _ hs, sub_sub_cancel] using he

end MathEconLib.Examples.Econometrics.InstrumentSensitivity
