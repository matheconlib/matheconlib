/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Loss ambiguity from finite spectral measurements

A finite nonnegative spectral energy record has a total mass and a loss given
by the energy at nonzero eigenvalues. A filter vanishing at zero, whose values
on the remaining spectrum lie between `C-1` and `C+1`, supplies an interval
of width at most `2 M / (C+1)`. In particular, two measured moments suffice
for the sharp quarter-mass ambiguity on the normalized spectral interval
`[1/2, 3/2]`. This module assumes the spectral energy record is given; it does
not construct an eigendecomposition.

For a concrete finite fitted problem, a residual in the span of the forbidden
normals, orthogonal to every feasible vector, certifies the minimum squared loss.
This supplies a direct check of finite examples without choosing an eigensolver.

Mathematical source: Zhongpai Gao (2026), *Tensor Geometry of Shared Representations:
Information, Realizability, and Learning*, arXiv:2612.37997v1, §13.2–13.4,
Theorems 24–25. Original Lean proofs of the finite spectral ledger and residual
certificate; no source code adapted.
-/

@[expose] public noncomputable section

open scoped BigOperators Matrix

namespace MathEconLib.Identification

section Spectral

variable {ι : Type*} [Fintype ι]

/-- Total spectral energy. -/
def spectralMass (w : ι → ℝ) : ℝ := ∑ i, w i

/-- Energy lost by removing all nonzero spectral modes. -/
def spectralLoss (eig w : ι → ℝ) : ℝ := ∑ i, if eig i = 0 then 0 else w i

/-- A power moment of the finite spectral energy record. -/
def spectralMoment (eig w : ι → ℝ) (k : ℕ) : ℝ := ∑ i, w i * (eig i) ^ k

/-- A spectral filter is evaluated against the energy weights. -/
def spectralScore (eig w : ι → ℝ) (p : ℝ → ℝ) : ℝ := ∑ i, w i * p (eig i)

/-- A zero-vanishing filter with scaled approximation envelope yields a loss
interval and an absolute width bound. -/
theorem spectral_loss_interval (eig w : ι → ℝ) (p : ℝ → ℝ) (C : ℝ)
    (hC : 1 < C) (hw : ∀ i, 0 ≤ w i) (hp₀ : p 0 = 0)
    (hp : ∀ i, eig i ≠ 0 → C - 1 ≤ p (eig i) ∧ p (eig i) ≤ C + 1) :
    let M := spectralMass w
    let F := spectralLoss eig w
    let q := spectralScore eig w p
    q / (C + 1) ≤ F ∧ F ≤ min M (q / (C - 1)) ∧
      min M (q / (C - 1)) - q / (C + 1) ≤ 2 * M / (C + 1) := by
  classical
  dsimp only
  have hlow : (C - 1) * spectralLoss eig w ≤ spectralScore eig w p := by
    unfold spectralLoss spectralScore
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases h : eig i = 0
    · simp [h, hp₀]
    · rw [ite_eq_right h, mul_comm (C - 1)]
      exact mul_le_mul_of_nonneg_left (hp i h).1 (hw i)
  have hhigh : spectralScore eig w p ≤ (C + 1) * spectralLoss eig w := by
    unfold spectralLoss spectralScore
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases h : eig i = 0
    · simp [h, hp₀]
    · rw [ite_eq_right h, mul_comm (C + 1)]
      exact mul_le_mul_of_nonneg_left (hp i h).2 (hw i)
  have hM : spectralLoss eig w ≤ spectralMass w := by
    unfold spectralLoss spectralMass
    apply Finset.sum_le_sum
    intro i _
    split <;> simp [hw]
  have hcP : 0 < C + 1 := by linarith
  have hcM : 0 < C - 1 := by linarith
  let q := spectralScore eig w p
  let lo := q / (C + 1)
  let hi := min (spectralMass w) (q / (C - 1))
  have hlo : lo * (C + 1) = q := div_mul_cancel₀ q hcP.ne'
  have hhi : hi * (C - 1) ≤ q := (le_div_iff₀ hcM).mp (min_le_right _ _)
  have hhiM : hi ≤ spectralMass w := min_le_left _ _
  refine ⟨(div_le_iff₀ hcP).mpr (by linarith),
    le_min hM ((le_div_iff₀ hcM).mpr (by linarith)), ?_⟩
  change hi - lo ≤ 2 * spectralMass w / (C + 1)
  apply (le_div_iff₀ hcP).mpr
  nlinarith only [hlo, hhi, hhiM]

/-- The normalized order-two spectral interval has width at most one quarter
of the total energy. The score is determined by the first two moments. -/
theorem quadratic_moment_loss_interval (eig w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (heig : ∀ i, eig i = 0 ∨ (1 / 2 ≤ eig i ∧ eig i ≤ 3 / 2)) :
    let M := spectralMass w
    let F := spectralLoss eig w
    let q := 16 * spectralMoment eig w 1 - 8 * spectralMoment eig w 2
    q / 8 ≤ F ∧ F ≤ min M (q / 6) ∧ min M (q / 6) - q / 8 ≤ M / 4 := by
  have hscore : spectralScore eig w (fun x => 16 * x - 8 * x ^ 2) =
      16 * spectralMoment eig w 1 - 8 * spectralMoment eig w 2 := by
    unfold spectralScore spectralMoment
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hpol (i : ι) (hi : eig i ≠ 0) :
      (7 : ℝ) - 1 ≤ 16 * eig i - 8 * (eig i) ^ 2 ∧
        16 * eig i - 8 * (eig i) ^ 2 ≤ 7 + 1 := by
    obtain ⟨h₁, h₂⟩ := (heig i).resolve_left hi
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
    · nlinarith [sq_nonneg (eig i - 1)]
  have h := spectral_loss_interval eig w (fun x => 16 * x - 8 * x ^ 2) 7
    (by norm_num) hw (by norm_num) hpol
  dsimp only at h ⊢
  rw [hscore] at h
  rw [show 2 * spectralMass w / ((7 : ℝ) + 1) = spectralMass w / 4 by ring] at h
  simpa only [show (7 : ℝ) + 1 = 8 by norm_num, show (7 : ℝ) - 1 = 6 by norm_num] using h

/-- Two spectral records of equal mass and equal first two moments have losses
differing by at most one quarter of their common mass. -/
theorem same_quadratic_moments_loss_gap_le (eig w v : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i)
    (heig : ∀ i, eig i = 0 ∨ (1 / 2 ≤ eig i ∧ eig i ≤ 3 / 2))
    (hm : spectralMass w = spectralMass v)
    (h₁ : spectralMoment eig w 1 = spectralMoment eig v 1)
    (h₂ : spectralMoment eig w 2 = spectralMoment eig v 2) :
    |spectralLoss eig w - spectralLoss eig v| ≤ spectralMass w / 4 := by
  have ha := quadratic_moment_loss_interval eig w hw heig
  have hb := quadratic_moment_loss_interval eig v hv heig
  dsimp only at ha hb
  rw [← hm, ← h₁, ← h₂] at hb
  rw [abs_le]
  constructor <;> linarith only [ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1]

end Spectral

section Refit

variable {ι κ : Type*} [Fintype κ]

/-- A finite Gram certificate gives an actual attaining minimum squared residual
loss under the constraints of a retained set of normals. -/
theorem exists_min_refit_of_gram (U : ι → κ → ℝ) (S : Finset ι)
    (y : κ → ℝ) (c : ι → ℝ)
    (hc : ∀ i ∈ S, ∑ j ∈ S, c j * (U i ⬝ᵥ U j) = U i ⬝ᵥ y) :
    ∃ z : κ → ℝ,
      (∀ i ∈ S, U i ⬝ᵥ z = 0) ∧
      (y - z) ⬝ᵥ (y - z) = ∑ i ∈ S, c i * (U i ⬝ᵥ y) ∧
      ∀ x : κ → ℝ, (∀ i ∈ S, U i ⬝ᵥ x = 0) →
        (y - z) ⬝ᵥ (y - z) ≤ (y - x) ⬝ᵥ (y - x) := by
  classical
  let r := ∑ i ∈ S, c i • U i
  let z := y - r
  have hr (i : ι) (hi : i ∈ S) : U i ⬝ᵥ r = U i ⬝ᵥ y := by
    change U i ⬝ᵥ (∑ j ∈ S, c j • U j) = _
    rw [dotProduct_sum]
    simpa only [dotProduct_smul, smul_eq_mul] using hc i hi
  have hz (i : ι) (hi : i ∈ S) : U i ⬝ᵥ z = 0 := by
    change U i ⬝ᵥ (y - r) = 0
    rw [dotProduct_sub, hr i hi, sub_self]
  have he : y - z = r := by simp [z]
  refine ⟨z, hz, ?_, ?_⟩
  · rw [he]
    calc
      r ⬝ᵥ r = ∑ i ∈ S, c i * (U i ⬝ᵥ r) := by
        change (∑ i ∈ S, c i • U i) ⬝ᵥ r = _
        rw [sum_dotProduct]
        apply Finset.sum_congr rfl
        intro i _
        rw [dotProduct_comm, dotProduct_smul, smul_eq_mul, dotProduct_comm r (U i)]
      _ = _ := Finset.sum_congr rfl fun i hi => by rw [hr i hi]
  · intro x hx
    let v := z - x
    have hov (i : ι) (hi : i ∈ S) : U i ⬝ᵥ v = 0 := by
      change U i ⬝ᵥ (z - x) = 0
      rw [dotProduct_sub, hz i hi, hx i hi, sub_self]
    have ho : r ⬝ᵥ v = 0 := by
      change (∑ i ∈ S, c i • U i) ⬝ᵥ v = 0
      rw [sum_dotProduct]
      apply Finset.sum_eq_zero
      intro i hi
      rw [dotProduct_comm, dotProduct_smul, dotProduct_comm v (U i), hov i hi, smul_zero]
    have hl : (r + v) ⬝ᵥ r = r ⬝ᵥ r := by
      rw [dotProduct_comm, dotProduct_add, ho, add_zero]
    have hright : (r + v) ⬝ᵥ v = v ⬝ᵥ v := by
      rw [dotProduct_comm, dotProduct_add, dotProduct_comm v r, ho, zero_add]
    have hdecomp : y - x = r + v := by
      simp only [v, z]
      abel
    rw [he, hdecomp, dotProduct_add, hl, hright]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i))

end Refit

end MathEconLib.Identification
