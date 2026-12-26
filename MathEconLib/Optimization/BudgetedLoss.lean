/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Exact worst-case loss under a budget of fractional shocks

For a finite portfolio of signed exposures, an adversary can spend up to B
units of shock, at most one on each coordinate. Greedily taking a largest
positive exposure gives both a worst shock and a minimizing threshold.
The threshold is zero or an observed exposure. This is the budget of
uncertainty model of Bertsimas and Sim (2004), The Price of Robustness.
-/

@[expose] public section

namespace MathEconLib.BudgetedLoss

variable {I : Type*} {B : ℝ}

private theorem greedy (s : Finset I) (w : I → ℝ) (hB : 0 ≤ B) :
    ∃ (z : I → ℝ) (t : ℝ), (∀ i ∈ s, z i ∈ Set.Icc 0 1) ∧ (∑ i ∈ s, z i) ≤ B ∧
      0 ≤ t ∧ (t = 0 ∨ ∃ i ∈ s, t = w i) ∧
      ∑ i ∈ s, w i * z i = t * B + ∑ i ∈ s, max 0 (w i - t) := by
  classical
  induction s using Finset.strongInductionOn generalizing B with
  | _ s ih =>
    by_cases hn : ∀ i ∈ s, w i ≤ 0
    · refine ⟨fun _ ↦ 0, 0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩, by simpa using hB, le_rfl,
        Or.inl rfl, ?_⟩
      simp only [mul_zero, Finset.sum_const_zero, zero_mul, zero_add, sub_zero]
      exact (Finset.sum_eq_zero fun i hi ↦ max_eq_left (hn i hi)).symm
    push Not at hn
    obtain ⟨j, hj, hjp⟩ := hn
    obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image s w ⟨j, hj⟩
    have hp := hjp.le.trans (hmax j hj)
    by_cases h : B ≤ 1
    · refine ⟨fun i ↦ if i = k then B else 0, w k, ?_, ?_, hp, Or.inr ⟨k, hk, rfl⟩, ?_⟩
      · intro i _
        dsimp only
        split
        · exact ⟨hB, h⟩
        · exact ⟨le_rfl, zero_le_one⟩
      · simp [hk]
      · have hz : ∑ i ∈ s, max 0 (w i - w k) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ max_eq_left (sub_nonpos.mpr (hmax i hi))
        simp [hz, mul_ite, hk]
    obtain ⟨z, t, hz, hs, ht, hm, he⟩ :=
      ih (s.erase k) (Finset.erase_ssubset hk) (B := B - 1) (by linarith)
    have ht' : t ≤ w k := by
      rcases hm with rfl | ⟨i, hi, rfl⟩
      · exact hp
      · exact hmax i (Finset.mem_of_mem_erase hi)
    let y := fun i ↦ if i = k then (1 : ℝ) else z i
    have hy (i) (hi : i ∈ s.erase k) : y i = z i := ite_eq_right (Finset.ne_of_mem_erase hi)
    have hyk : y k = 1 := ite_eq_left rfl
    refine ⟨y, t, ?_, ?_, ht, ?_, ?_⟩
    · intro i hi
      by_cases e : i = k
      · subst i
        rw [hyk]
        exact ⟨zero_le_one, le_rfl⟩
      · rw [hy i (Finset.mem_erase.mpr ⟨e, hi⟩)]
        exact hz i (Finset.mem_erase.mpr ⟨e, hi⟩)
    · rw [← Finset.sum_erase_add s y hk, hyk, Finset.sum_congr rfl hy]
      linarith
    · exact hm.imp_right fun ⟨i, hi, e⟩ ↦ ⟨i, Finset.mem_of_mem_erase hi, e⟩
    · have he' : ∑ i ∈ s.erase k, w i * y i = ∑ i ∈ s.erase k, w i * z i :=
        Finset.sum_congr rfl fun i hi ↦ congrArg (w i * ·) (hy i hi)
      rw [← Finset.sum_erase_add s (fun i ↦ w i * y i) hk,
        ← Finset.sum_erase_add s (fun i ↦ max 0 (w i - t)) hk, he', he, hyk,
        max_eq_right (sub_nonneg.mpr ht')]
      linarith

variable [Fintype I] {z w : I → ℝ} {t : ℝ}

/-- Feasible fractional shocks under the common budget. -/
def Allowed (B : ℝ) (z : I → ℝ) : Prop :=
  (∀ i, z i ∈ Set.Icc 0 1) ∧ ∑ i, z i ≤ B

/-- Dual cost at threshold t. -/
noncomputable def bound (w : I → ℝ) (B t : ℝ) : ℝ :=
  t * B + ∑ i, max 0 (w i - t)

/-- Every nonnegative threshold bounds the loss. -/
theorem weak (w : I → ℝ) (hz : Allowed B z) (ht : 0 ≤ t) :
    ∑ i, w i * z i ≤ bound w B t := by
  have h (i : I) : w i * z i ≤ t * z i + max 0 (w i - t) := by
    have hu := mul_le_mul_of_nonneg_right (le_max_right 0 (w i - t)) (hz.1 i).1
    have hv := mul_le_mul_of_nonneg_left (hz.1 i).2 (le_max_left 0 (w i - t))
    linarith
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ h i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  unfold bound
  linarith [mul_le_mul_of_nonneg_left hz.2 ht]

/-- A worst shock and a minimizing threshold attain the same value. -/
theorem strong (w : I → ℝ) (hB : 0 ≤ B) :
    ∃ (z : I → ℝ) (t : ℝ), Allowed B z ∧ 0 ≤ t ∧ (t = 0 ∨ ∃ i, t = w i) ∧
      ∑ i, w i * z i = bound w B t := by
  obtain ⟨z, t, hz, hs, ht, hm, he⟩ := greedy Finset.univ w hB
  exact ⟨z, t, ⟨fun i ↦ hz i (Finset.mem_univ i), hs⟩, ht,
    hm.imp_right fun ⟨i, _, e⟩ ↦ ⟨i, e⟩, he⟩

/-- Universal protection is equivalent to one of finitely many certificates. -/
theorem robust_iff (w : I → ℝ) (hB : 0 ≤ B) (L : ℝ) :
    (∀ z, Allowed B z → ∑ i, w i * z i ≤ L) ↔
      ∃ t, 0 ≤ t ∧ (t = 0 ∨ ∃ i, t = w i) ∧ bound w B t ≤ L := by
  constructor
  · intro h
    obtain ⟨z, t, hz, ht, hm, he⟩ := strong w hB
    exact ⟨t, ht, hm, he ▸ h z hz⟩
  · rintro ⟨t, ht, _, hl⟩ z hz
    exact (weak w hz ht).trans hl

/-- Both extrema exist, even with ties, signed exposures or an empty index type. -/
theorem extrema (w : I → ℝ) (hB : 0 ≤ B) :
    ∃ L, IsGreatest {l | ∃ z, Allowed B z ∧ l = ∑ i, w i * z i} L ∧
      IsLeast {l | ∃ t, 0 ≤ t ∧ l = bound w B t} L := by
  obtain ⟨z, t, hz, ht, _, he⟩ := strong w hB
  refine ⟨bound w B t, ⟨⟨z, hz, he.symm⟩, ?_⟩, ⟨⟨t, ht, rfl⟩, ?_⟩⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact weak w hy ht
  · rintro _ ⟨u, hu, rfl⟩
    exact he.symm.trans_le (weak w hz hu)

/-- A matching threshold prices a budget change. Every loss at the revised
budget lies below the old optimum plus the threshold times the change. -/
theorem reprice {C : ℝ} {y : I → ℝ} (hy : Allowed C y) (ht : 0 ≤ t)
    (he : ∑ i, w i * z i = bound w B t) :
    (∑ i, w i * y i) - (∑ i, w i * z i) ≤ t * (C - B) := by
  have h := weak w hy ht
  unfold bound at he h
  linarith

/-- For fixed input quantities x, nominal yields a and yield drops d, a target
is guaranteed exactly when a threshold certifies it. In blending, a is the
nominal assay and the target is the required mass of the component. -/
theorem delivery_iff (a d x : I → ℝ) (hB : 0 ≤ B) (Q : ℝ) :
    (∀ z, Allowed B z → Q ≤ ∑ i, (a i - d i * z i) * x i) ↔
      ∃ t, 0 ≤ t ∧ (t = 0 ∨ ∃ i, t = d i * x i) ∧
        bound (fun i ↦ d i * x i) B t ≤ (∑ i, a i * x i) - Q := by
  rw [← robust_iff (fun i ↦ d i * x i) hB]
  apply forall_congr'
  intro z
  apply forall_congr'
  intro _
  have e : (∑ i, (a i - d i * z i) * x i) =
      (∑ i, a i * x i) - ∑ i, d i * x i * z i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [sub_mul, mul_right_comm (d i)]
  rw [e, le_sub_comm]

end MathEconLib.BudgetedLoss
