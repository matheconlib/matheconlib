/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Macroeconomics.LeontiefSavings
import Mathlib.Tactic.Linarith

/-!
# Uniform finite-tier certificates

Iterate input requirements from zero. An upper technology gives one surplus
certificate for the entire uncertainty box. An exact tail budget is
obtained by propagating the omitted demand.
-/

@[expose] public section

namespace MathEconLibExamples.Leontief

open Matrix

variable {I : Type*} [Fintype I] {A U : Matrix I I ℝ} {d w : I → ℝ}

/-- The upper corner belongs to the box, including for zero-width intervals. -/
theorem productive_box_iff (h : ∀ i j, A i j ≤ U i j) :
    (∀ T : Matrix I I ℝ, (∀ i j, A i j ≤ T i j) →
      (∀ i j, T i j ≤ U i j) → Productive T) ↔ Productive U :=
  ⟨fun H ↦ H U h (fun _ _ ↦ le_rfl), fun hp _ _ ht ↦ productive_of_reduction hp ht⟩

/-- The first k terms, with final demand counted as the first term. -/
noncomputable def tiers (A : Matrix I I ℝ) (d : I → ℝ) : ℕ → I → ℝ
  | 0 => 0
  | k + 1 => A *ᵥ tiers A d k + d

variable [DecidableEq I]

/-- The residual is precisely the demand on the next supplier tier. -/
theorem tier_residual (A : Matrix I I ℝ) (d : I → ℝ) (k : ℕ) :
    d - (1 - A) *ᵥ tiers A d k = A ^ k *ᵥ d := by
  induction k with
  | zero => simp [tiers]
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec, ← ih, tiers, sub_mulVec, one_mulVec,
      sub_mulVec, one_mulVec, mulVec_sub, mulVec_sub, mulVec_add]
    funext i
    simp only [Pi.sub_apply, Pi.add_apply]
    linarith

/-- A local test bounds all omitted tiers, with no inverse needed to
check the hypothesis. Equality is attained for an exact residual cover. -/
theorem tier_bound (ha : ∀ i j, 0 ≤ A i j) (hp : Productive A) (k : ℕ)
    (h : A ^ k *ᵥ d ≤ (1 - A) *ᵥ w) :
    (1 - A)⁻¹ *ᵥ d - tiers A d k ≤ w := by
  apply compare_plans ha hp
  have hu := ((inverse_iff ha).mp hp).1
  rw [mulVec_sub, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu),
    one_mulVec, tier_residual]
  exact h

/-- Exactness of the residual certificate for every horizon. -/
theorem tier_exact (ha : ∀ i j, 0 ≤ A i j) (hp : Productive A) (k : ℕ) :
    (1 - A)⁻¹ *ᵥ d - tiers A d k = (1 - A)⁻¹ *ᵥ (A ^ k *ᵥ d) := by
  have hu := ((inverse_iff ha).mp hp).1
  rw [← tier_residual, mulVec_sub, mulVec_mulVec (tiers A d k),
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hu), one_mulVec]

/-- One envelope for every technology below U. In a scalar economy
with A = U = q and d = (1 − q)w the bound is exact at every k. -/
theorem tier_geometric (ha : ∀ i j, 0 ≤ A i j) (hu : ∀ i j, A i j ≤ U i j)
    (hw : ∀ i, 0 < w i) {q : ℝ} (hq : 0 ≤ q) (hlt : q < 1)
    (hc : U *ᵥ w ≤ q • w) (hd : d ≤ (1 - U) *ᵥ w) (k : ℕ) :
    (1 - A)⁻¹ *ᵥ d - tiers A d k ≤ (q ^ k) • w := by
  have ham : A *ᵥ w ≤ U *ᵥ w := fun i ↦ Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_right (hu i j) (hw j).le
  have hp := (weighted_iff ha).mpr ⟨w, q, hw, hq, hlt, ham.trans hc⟩
  induction k with
  | zero =>
    rw [pow_zero, one_smul]
    apply tier_bound ha hp
    rw [pow_zero, one_mulVec]
    exact hd.trans (by rw [sub_mulVec, sub_mulVec]; exact sub_le_sub_left ham _)
  | succ k ih =>
    have he := (output_iff ha hp ((1 - A)⁻¹ *ᵥ d) d).mpr rfl
    rw [tiers, he, add_sub_add_right_eq_sub, ← mulVec_sub]
    apply (inputs_mono ha ih).trans
    rw [mulVec_smul, pow_succ, mul_smul]
    exact fun i ↦ mul_le_mul_of_nonneg_left ((ham.trans hc) i) (pow_nonneg hq k)

end MathEconLibExamples.Leontief
