/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.BayesianTailRestart
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Agricultural warning and insurance

A warning has probability τ. Conditional on the warning, uninsured damage
of one unit has probability τ. Insurance costs one unit on the warning cell.
Thus restarting a tail-risk decision makes insurance a local tie, but its
root tail loss is one rather than τ. This is an idealized model, not empirical
crop-loss data. The warning reaches a decision before losses occur.
-/

@[expose] public section
open BigOperators MathEconLib.Probability MathEconLib.Probability.FinDist

namespace MathEconLibTest.BayesianTailRestart

private noncomputable def reportWeights (τ : ℝ) (hτ : 0 ≤ τ) (hu : τ ≤ 1) : FinDist Bool :=
  ⟨fun b ↦ if b then τ else 1 - τ, by
    intro b
    cases b
    · exact sub_nonneg.mpr hu
    · exact hτ,
    by rw [Fintype.sum_bool]; change τ + (1 - τ) = 1; ring⟩

private noncomputable def warningLaw (τ : ℝ) (hτ : 0 ≤ τ) (hu : τ ≤ 1) :
    FinDist (Option Bool) :=
  ⟨fun s ↦ match s with
    | none => 0
    | some b => if b then τ else 1 - τ,
    by
      intro s
      cases s with
      | none => exact le_rfl
      | some b =>
        cases b
        · exact sub_nonneg.mpr hu
        · exact hτ,
    by rw [Fintype.sum_option, Fintype.sum_bool]; change 0 + (τ + (1 - τ)) = 1; ring⟩

private def insuranceLoss : Option Bool → ℝ
  | none => 0
  | some _ => 1

private def hazardLoss : Option Bool → ℝ
  | some true => 1
  | _ => 0

private theorem warning_expect (τ : ℝ) (hτ : 0 ≤ τ) (hu : τ ≤ 1) (f : Option Bool → ℝ) :
    (warningLaw τ hτ hu).expect f = τ * f (some true) + (1 - τ) * f (some false) := by
  rw [expect_eq_sum, Fintype.sum_option, Fintype.sum_bool]
  change 0 * f none + (τ * f (some true) + (1 - τ) * f (some false)) = _
  ring

/-- All positive-mass posterior certificates hold at every threshold; the
prior tail optima are attained exactly at 1 and τ respectively. The factor
1/τ and the additive (1−τ) bound cannot be lowered for this policy class. -/
theorem warning_restart_sharp (τ : ℝ) (hτ : 0 < τ) (hu : τ ≤ 1) :
    ∃ w : FinDist Bool, ∃ post : Bool → FinDist (Option Bool), ∃ q : FinDist (Option Bool),
      ∃ x y : Option Bool → ℝ,
      (∀ s, 0 ≤ x s ∧ x s ≤ 1 ∧ 0 ≤ y s ∧ y s ≤ 1) ∧
      (∀ s, τ * q.pmf s ≤ (w.finMixture post).pmf s) ∧
      (∀ b t, (post b).expect x ≤ t + (post b).expect (fun s ↦ max 0 (y s - t)) / τ) ∧
      (∀ b, ∃ v,
        IsLeast (Set.range (fun t : ℝ ↦ t + (post b).expect (fun s ↦ max 0 (x s - t)) / τ)) v ∧
        IsLeast (Set.range (fun t : ℝ ↦ t + (post b).expect (fun s ↦ max 0 (y s - t)) / τ)) v) ∧
      IsLeast (Set.range (fun t : ℝ ↦ t + (w.finMixture post).expect (fun s ↦ max 0 (x s - t)) / τ)) 1 ∧
      IsLeast (Set.range (fun t : ℝ ↦ t + (w.finMixture post).expect (fun s ↦ max 0 (y s - t)) / τ)) τ := by
  classical
  let w := reportWeights τ hτ.le hu
  let q := warningLaw τ hτ.le hu
  let post : Bool → FinDist (Option Bool) := fun b ↦ if b then q else FinDist.pure none
  let p := w.finMixture post
  let x := insuranceLoss
  let y := hazardLoss
  have hxq : q.expect x = 1 := by
    change (warningLaw τ hτ.le hu).expect x = 1
    rw [warning_expect]
    change τ * 1 + (1 - τ) * 1 = 1
    ring
  have hyq : q.expect y = τ := by
    change (warningLaw τ hτ.le hu).expect y = τ
    rw [warning_expect]
    change τ * 1 + (1 - τ) * 0 = τ
    ring
  have hcap (s : Option Bool) : τ * q.pmf s ≤ p.pmf s := by
    change τ * q.pmf s ≤ (w.finMixture post).pmf s
    rw [finMixture_pmf, Fintype.sum_bool]
    change τ * q.pmf s ≤ τ * q.pmf s + (1 - τ) * (FinDist.pure none : FinDist (Option Bool)).pmf s
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hu) ((FinDist.pure none).nonneg s))
  have hc (s : Option Bool) : τ * (FinDist.pure (some true) : FinDist (Option Bool)).pmf s ≤ q.pmf s := by
    cases s with
    | none => change τ * 0 ≤ 0; rw [mul_zero]
    | some b =>
      cases b
      · change τ * 0 ≤ 1 - τ
        rw [mul_zero]
        exact sub_nonneg.mpr hu
      · change τ * 1 ≤ τ
        rw [mul_one]
  have hz (s : Option Bool) :
      τ * (FinDist.pure none : FinDist (Option Bool)).pmf s ≤ (FinDist.pure none : FinDist (Option Bool)).pmf s := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hu ((FinDist.pure none : FinDist (Option Bool)).nonneg s)
  have hlocal (b : Bool) (t : ℝ) : (post b).expect x ≤
      t + (post b).expect (fun s ↦ max 0 (y s - t)) / τ := by
    cases b
    · change (FinDist.pure none : FinDist (Option Bool)).expect x ≤
        t + (FinDist.pure none : FinDist (Option Bool)).expect (fun s ↦ max 0 (y s - t)) / τ
      have h := tail_law_le_threshold (FinDist.pure none) (FinDist.pure none) τ y t hτ hz
      rw [expect_pure] at h ⊢
      exact h
    · change q.expect x ≤ t + q.expect (fun s ↦ max 0 (y s - t)) / τ
      rw [hxq]
      have h := tail_law_le_threshold q (FinDist.pure (some true)) τ y t hτ hc
      rw [expect_pure] at h
      exact h
  have hroot : p.expect y = τ * τ := by
    change (w.finMixture post).expect y = τ * τ
    rw [expect_finMixture, expect_eq_sum, Fintype.sum_bool]
    change τ * q.expect y + (1 - τ) * (FinDist.pure none : FinDist (Option Bool)).expect y = τ * τ
    rw [hyq, expect_pure]
    change τ * τ + (1 - τ) * 0 = τ * τ
    ring
  have hxy (s : Option Bool) : 0 ≤ x s ∧ x s ≤ 1 ∧ 0 ≤ y s ∧ y s ≤ 1 := by
    cases s with
    | none =>
      norm_num [x, y, insuranceLoss, hazardLoss]
    | some b =>
      cases b <;> norm_num [x, y, insuranceLoss, hazardLoss]
  have hties (b : Bool) : ∃ v,
      IsLeast (Set.range (fun t : ℝ ↦ t + (post b).expect (fun s ↦ max 0 (x s - t)) / τ)) v ∧
      IsLeast (Set.range (fun t : ℝ ↦ t + (post b).expect (fun s ↦ max 0 (y s - t)) / τ)) v := by
    cases b
    · refine ⟨0, ?_, ?_⟩
      · constructor
        · refine ⟨0, ?_⟩
          change 0 + (FinDist.pure none : FinDist (Option Bool)).expect (fun s ↦ max 0 (x s - 0)) / τ = 0
          rw [expect_pure]
          change 0 + max (0 : ℝ) (0 - 0) / τ = 0
          norm_num
        · rintro _ ⟨t,rfl⟩
          change 0 ≤ t + (FinDist.pure none : FinDist (Option Bool)).expect (fun s ↦ max 0 (x s - t)) / τ
          have h := tail_law_le_threshold (FinDist.pure none) (FinDist.pure none) τ x t hτ hz
          rw [expect_pure] at h
          exact h
      · constructor
        · refine ⟨0, ?_⟩
          change 0 + (FinDist.pure none : FinDist (Option Bool)).expect (fun s ↦ max 0 (y s - 0)) / τ = 0
          rw [expect_pure]
          change 0 + max (0 : ℝ) (0 - 0) / τ = 0
          norm_num
        · rintro _ ⟨t,rfl⟩
          change 0 ≤ t + (FinDist.pure none : FinDist (Option Bool)).expect (fun s ↦ max 0 (y s - t)) / τ
          have h := tail_law_le_threshold (FinDist.pure none) (FinDist.pure none) τ y t hτ hz
          rw [expect_pure] at h
          exact h
    · refine ⟨1, ?_, ?_⟩
      · constructor
        · refine ⟨1, ?_⟩
          change 1 + q.expect (fun s ↦ max 0 (x s - 1)) / τ = 1
          have hz' : (fun s ↦ max 0 (x s - 1)) = fun _ ↦ (0 : ℝ) := by
            funext s
            exact max_eq_left (sub_nonpos.mpr (hxy s).2.1)
          rw [hz', expect_const, zero_div, add_zero]
        · rintro _ ⟨t,rfl⟩
          change 1 ≤ t + q.expect (fun s ↦ max 0 (x s - t)) / τ
          have h := tail_law_le_threshold q (FinDist.pure (some true)) τ x t hτ hc
          rw [expect_pure] at h
          exact h
      · constructor
        · refine ⟨0, ?_⟩
          change 0 + q.expect (fun s ↦ max 0 (y s - 0)) / τ = 1
          have hy : (fun s ↦ max 0 (y s - 0)) = y := by
            funext s
            rw [sub_zero, max_eq_right (hxy s).2.2.1]
          rw [hy, hyq, zero_add, div_self hτ.ne']
        · rintro _ ⟨t,rfl⟩
          have h := hlocal true t
          change q.expect x ≤ t + q.expect (fun s ↦ max 0 (y s - t)) / τ at h
          rw [hxq] at h
          exact h
  refine ⟨w, post, q, x, y, hxy, hcap, hlocal, hties, ?_, ?_⟩
  · constructor
    · refine ⟨1, ?_⟩
      change 1 + p.expect (fun s ↦ max 0 (x s - 1)) / τ = 1
      have hz' : (fun s ↦ max 0 (x s - 1)) = fun _ ↦ (0 : ℝ) := by
        funext s
        exact max_eq_left (sub_nonpos.mpr (hxy s).2.1)
      rw [hz', expect_const, zero_div, add_zero]
    · rintro _ ⟨t,rfl⟩
      have h := tail_law_le_threshold p q τ x t hτ hcap
      rwa [hxq] at h
  · constructor
    · refine ⟨0, ?_⟩
      change 0 + p.expect (fun s ↦ max 0 (y s - 0)) / τ = τ
      have hy : (fun s ↦ max 0 (y s - 0)) = y := by
        funext s
        rw [sub_zero, max_eq_right (hxy s).2.2.1]
      rw [hy, hroot, zero_add]
      exact (div_eq_iff hτ.ne').2 rfl
    · rintro _ ⟨t,rfl⟩
      have h := tail_law_le_threshold p q τ y t hτ hcap
      rwa [hyq] at h

end MathEconLibTest.BayesianTailRestart
