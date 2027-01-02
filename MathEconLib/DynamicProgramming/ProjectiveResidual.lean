/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ForMathlib.BirkhoffHopf
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A projective residual certificate for positive log-sum updates

This applies Feng Lin's native Birkhoff-Hopf estimate (MEL #996) to a
finite-state log-sum update with a fixed row reward. It does not use the
max/expected-value average reward operator of #987.

For a strictly positive square matrix and an admissible cross ratio
parameter, the update contracts spread with coefficient (q-1)/(q+1).
Given an additive eigenpair, the computed update residual bounds the
distance to the eigenvector modulo constants, in both directions.
The theorem is conditional on the eigenpair; it does not assert existence.
The identity matrix illustrates why positivity / common support matters.
-/

@[expose] public noncomputable section

namespace MathEconLib.DynamicProgramming.ProjectiveResidual

open MathEconLib.BirkhoffHopf

variable {S : Type*} [Fintype S] [Nonempty S]

/-- Log of a positive matrix product, with a fixed additive row reward. -/
def logUpdate (A : Matrix S S ℝ) (reward v : S → ℝ) : S → ℝ :=
  fun i ↦ reward i + Real.log (A.mulVec (Real.exp ∘ v) i)

/-- The same row reward cancels in a comparison of two continuations. -/
theorem logUpdate_contract (A : Matrix S S ℝ) (reward : S → ℝ)
    {q : ℝ} (hA : ∀ i j, 0 < A i j) (hq : 1 ≤ q)
    (hr : CrossRatioBound A q) (v w : S → ℝ) :
    spread (logUpdate A reward v - logUpdate A reward w) ≤
      (q - 1) / (q + 1) * spread (v - w) := by
  have he : logUpdate A reward v - logUpdate A reward w =
      fun i ↦ Real.log (A.mulVec (Real.exp ∘ v) i) -
        Real.log (A.mulVec (Real.exp ∘ w) i) := by
    funext i
    simp only [Pi.sub_apply, logUpdate]
    ring
  rw [he]
  exact spread_logMulVec_sub_le_linear hA hq hr v w

/-- Translation acts on a positive log-sum update by exactly the same constant. -/
theorem logUpdate_add_const (A : Matrix S S ℝ) (reward v : S → ℝ)
    (hA : ∀ i j, 0 < A i j) (c : ℝ) :
    logUpdate A reward (fun j ↦ v j + c) = fun i ↦ logUpdate A reward v i + c := by
  funext i
  have hp : 0 < A.mulVec (Real.exp ∘ v) i := by
    rw [Matrix.mulVec_apply_eq_sum]
    exact Finset.sum_pos (fun j _ ↦ mul_pos (hA i j) (Real.exp_pos _)) Finset.univ_nonempty
  have hm : A.mulVec (Real.exp ∘ fun j ↦ v j + c) i =
      A.mulVec (Real.exp ∘ v) i * Real.exp c := by
    simp only [Matrix.mulVec_apply_eq_sum, Function.comp_apply, Real.exp_add,
      Finset.sum_mul, mul_assoc]
  simp only [logUpdate, hm, Real.log_mul hp.ne' (Real.exp_pos c).ne', Real.log_exp]
  ring

private theorem ordered_le_spread {T : Type*} [Finite T] (f : T → ℝ) (i j : T) :
    f i - f j ≤ spread f :=
  (le_abs_self _).trans (abs_sub_le_spread (Set.finite_range f).isBounded i j)

/-- The residual measures the projective error, in both directions. In
particular it needs no knowledge of the unknown additive eigenvalue. -/
theorem residual_bounds (A : Matrix S S ℝ) (reward : S → ℝ)
    {q : ℝ} (hA : ∀ i j, 0 < A i j) (hq : 1 ≤ q)
    (hr : CrossRatioBound A q) (v w : S → ℝ) {g : ℝ}
    (hw : ∀ i, logUpdate A reward w i = w i + g) :
    (1 - (q - 1) / (q + 1)) * spread (v - w) ≤
      spread (v - logUpdate A reward v) ∧
    spread (v - logUpdate A reward v) ≤
      (1 + (q - 1) / (q + 1)) * spread (v - w) := by
  let k := (q - 1) / (q + 1)
  let Tv := logUpdate A reward v
  let Tw := logUpdate A reward w
  have hc : spread (Tv - Tw) ≤ k * spread (v - w) :=
    logUpdate_contract A reward hA hq hr v w
  have hleft : spread (v - w) ≤ spread (v - Tv) + k * spread (v - w) := by
    apply spread_le
    intro i j
    have h₁ := ordered_le_spread (v - Tv) i j
    have h₂ := (ordered_le_spread (Tv - Tw) i j).trans hc
    simp only [Pi.sub_apply] at h₁ h₂ ⊢
    have hi : Tw i = w i + g := hw i
    have hj : Tw j = w j + g := hw j
    linarith
  have hright : spread (v - Tv) ≤ spread (v - w) + k * spread (v - w) := by
    apply spread_le
    intro i j
    have h₁ := ordered_le_spread (v - w) i j
    have h₂ := (ordered_le_spread (Tv - Tw) j i).trans hc
    simp only [Pi.sub_apply] at h₁ h₂ ⊢
    have hi : Tw i = w i + g := hw i
    have hj : Tw j = w j + g := hw j
    linarith
  change (1 - k) * spread (v - w) ≤ spread (v - Tv) ∧
    spread (v - Tv) ≤ (1 + k) * spread (v - w)
  constructor <;> linarith only [hleft, hright]

/-- A computable residual gives an upper bound on the unknown projective error. -/
theorem error_le_residual_div (A : Matrix S S ℝ) (reward : S → ℝ)
    {q : ℝ} (hA : ∀ i j, 0 < A i j) (hq : 1 ≤ q)
    (hr : CrossRatioBound A q) (v w : S → ℝ) {g : ℝ}
    (hw : ∀ i, logUpdate A reward w i = w i + g) :
    spread (v - w) ≤ (q + 1) / 2 * spread (v - logUpdate A reward v) := by
  have hh := (residual_bounds A reward hA hq hr v w hw).1
  have hqpos : 0 < q + 1 := by linarith
  have he : 1 - (q - 1) / (q + 1) = 2 / (q + 1) := by
    field_simp [hqpos.ne']
    ring
  rw [he, div_mul_eq_mul_div] at hh
  have hh' := (div_le_iff₀ hqpos).mp hh
  calc
    spread (v - w) = (2 * spread (v - w)) / 2 := by ring
    _ ≤ (spread (v - logUpdate A reward v) * (q + 1)) / 2 :=
      div_le_div_of_nonneg_right hh' (by norm_num)
    _ = (q + 1) / 2 * spread (v - logUpdate A reward v) := by ring

/-- Two additive eigenvectors of the positive update differ only by a constant. -/
theorem eigenvectors_eq_mod_const (A : Matrix S S ℝ) (reward : S → ℝ)
    {q : ℝ} (hA : ∀ i j, 0 < A i j) (hq : 1 ≤ q)
    (hr : CrossRatioBound A q) (v w : S → ℝ) {g h : ℝ}
    (hv : ∀ i, logUpdate A reward v i = v i + h)
    (hw : ∀ i, logUpdate A reward w i = w i + g) :
    ∃ c : ℝ, ∀ i, v i = w i + c := by
  have hr0 : spread (v - logUpdate A reward v) = 0 := by
    apply (spread_eq_zero_iff (Set.finite_range (v - logUpdate A reward v)).isBounded).2
    intro i j
    simp only [Pi.sub_apply, hv]
    ring
  have h0 := error_le_residual_div A reward hA hq hr v w hw
  rw [hr0, mul_zero] at h0
  have hz : spread (v - w) = 0 := le_antisymm h0 (spread_nonneg _)
  obtain ⟨i⟩ := ‹Nonempty S›
  refine ⟨v i - w i, fun j ↦ ?_⟩
  have he := (spread_eq_zero_iff (Set.finite_range (v - w)).isBounded).1 hz j i
  simp only [Pi.sub_apply] at he
  linarith

/-- If zero entries are allowed, even this simplest update need not contract.
The identity preserves every log vector, and no finite cross-ratio bound holds. -/
theorem identity_logUpdate (v : Fin 2 → ℝ) :
    logUpdate (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 0) v = v := by
  funext i
  simp [logUpdate]

theorem identity_no_crossRatio (q : ℝ) :
    ¬ CrossRatioBound (1 : Matrix (Fin 2) (Fin 2) ℝ) q := by
  intro h
  have hh := h (0 : Fin 2) 1 0 1
  norm_num [Matrix.one_apply] at hh

/-- The two-state identity has nonconstant fixed vectors, so every strict
spread coefficient is invalid without the positive-cross-ratio hypothesis. -/
theorem identity_not_strict_contraction {k : ℝ} (hk : k < 1) :
    ¬ ∀ v w : Fin 2 → ℝ,
      spread (logUpdate (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 0) v -
        logUpdate (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 0) w) ≤
        k * spread (v - w) := by
  intro h
  let v : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  let w : Fin 2 → ℝ := fun _ ↦ 0
  have hd := ordered_le_spread (v - w) 1 0
  norm_num [v, w, Pi.sub_apply] at hd
  have hpos : 0 < spread (v - w) := by linarith
  have hc := h v w
  simp only [identity_logUpdate] at hc
  have hk' : k * spread (v - w) < spread (v - w) := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hk hpos
  exact (not_le_of_gt hk') hc

end MathEconLib.DynamicProgramming.ProjectiveResidual
