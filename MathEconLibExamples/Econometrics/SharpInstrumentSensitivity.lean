/-
Copyright (c) 2026 Tetsuya Kaji, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji, Bo Cowgill
-/
module

public import MathEconLib.Econometrics.Identification.LinearSensitivity
public import MathEconLibExamples.Econometrics.DualRepresentation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Imperfect instruments with more instrument values than needed

The model is `Y = h(D) + U` with an unrestricted structural function `h` and `|E[U | Z = z]| ≤ r z`.
The bound allows a violation of the conditional moment restriction, for example from a direct effect
of the instrument in an otherwise valid structural model. With `r z = 0`, the restriction holds
exactly at `z`. Several weights on the conditional outcome means can represent the same contrast of
`h`. They agree when all the restrictions hold exactly, but can lead to different bounds when they
do not.

In the worked example, a treatment has three values, and two instrument values have the same first
stage but different mean outcomes. The first-stage map has a nontrivial kernel, so even exact
moments that fit the model would not identify the whole structural function. If every error is at
most `ε`, the data fit the model exactly when `ε ≥ 1 / 2`, and the sharp identified set of the
contrast `h 2 - h 0` is then `[6 - 4 * ε, 4 + 4 * ε]`. The lower endpoint uses one of the two
instrument values and the upper endpoint uses the other, and no single choice of weights gives this
interval.

With an exact first moment and errors in `[0, δ]` at the other two, the smallest admissible
allowance is one. At that allowance the contrast is exactly four.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.Econometrics.SharpInstrumentSensitivity

open MathEconLib.Identification DualRepresentation Matrix Finset

/-- The sharp identified set of the target `∑ x, l x * h x` when the mean of the structural error
given `Z = z` is at most `r z` in absolute value. Row `z` of `P` is the distribution of the
treatment given `Z = z`, and `p z` is the mean outcome given `Z = z`. -/
theorem mem_identifiedSet_instrument_iff {X Z : Type*} [Fintype X] [Fintype Z]
    (P : Matrix Z X ℝ) (l : X → ℝ) (p r : Z → ℝ) (t : ℝ)
    (hs : ∃ h : X → ℝ, ∀ z, |p z - (P *ᵥ h) z| ≤ r z) :
    t ∈ identifiedSet {m : (X → ℝ) × (Z → ℝ) | ∀ z, |m.2 z| ≤ r z}
        (fun m => P.mulVecLin m.1 + m.2) (fun m => total l m.1) p ↔
      ∀ q : Z → ℝ, q ᵥ* P = l → |q ⬝ᵥ p - t| ≤ ∑ z, |q z| * r z := by
  rw [mem_identifiedSet_box_iff hs]
  refine forall_congr' fun q => imp_congr_left ?_
  simp only [mulVecLin_apply, dotProduct_mulVec]
  exact dotProduct_eq_iff

/-- The first stage of `DualRepresentation.firstStage`, with its second instrument value split in
two. -/
def firstStage : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 2, 1 / 2, 0; 0, 1 / 2, 1 / 2; 0, 1 / 2, 1 / 2]

/-- Mean outcomes by instrument value. The last two would be equal if the moment restrictions
held exactly. -/
def means : Fin 3 → ℝ := ![1, 3, 4]

/-- The structural functions and errors when every conditional mean error is at most `ε`. -/
def models (ε : ℝ) : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) := {m | ∀ z, |m.2 z| ≤ ε}

/-- The weights that represent the contrast `h 2 - h 0`. They differ in how they divide the weight 2
between the last two instrument values. -/
theorem vecMul_firstStage_eq_iff (q : Fin 3 → ℝ) :
    q ᵥ* firstStage = ![-1, 0, 1] ↔ q 0 = -2 ∧ q 1 + q 2 = 2 := by
  have h : q ᵥ* firstStage = ![q 0 * (1 / 2), q 0 * (1 / 2) + q 1 * (1 / 2) + q 2 * (1 / 2),
      q 1 * (1 / 2) + q 2 * (1 / 2)] := by
    ext j
    fin_cases j <;> simp [vecMul, dotProduct, firstStage, Fin.sum_univ_three]
  rw [h, ← List.ofFn_inj]
  simp only [List.ofFn_succ, List.ofFn_zero, List.cons.injEq, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Matrix.cons_val, and_true]
  constructor
  · rintro ⟨h₀, h₁, h₂⟩
    constructor <;> linarith
  · rintro ⟨h₀, h₁⟩
    refine ⟨?_, ?_, ?_⟩ <;> linarith

private theorem firstStage_mul (h : Fin 3 → ℝ) :
    firstStage *ᵥ h = ![(h 0 + h 1) / 2, (h 1 + h 2) / 2, (h 1 + h 2) / 2] := by
  ext z
  fin_cases z <;> simp [firstStage, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- Some structural function fits the data exactly when `ε ≥ 1 / 2`. For smaller bounds, the two
instrument values with the same first stage contradict each other: the difference of their moments,
with weights `(0, 1, -1)`, eliminates the structural function and equals `-1`, so `1 ≤ 2 * ε`. -/
theorem exists_fit_iff (ε : ℝ) :
    (∃ h : Fin 3 → ℝ, ∀ z, |means z - (firstStage *ᵥ h) z| ≤ ε) ↔ 1 / 2 ≤ ε := by
  constructor
  · intro hf
    have hε : 0 ≤ ε := hf.elim fun _ h => (abs_nonneg _).trans (h 0)
    have := (exists_abs_sub_le_iff_forall_dotProduct (A := firstStage.mulVecLin)
      (r := fun _ => ε) fun _ => hε).mp hf ![0, 1, -1] fun h => by
        rw [mulVecLin_apply, firstStage_mul]; simp [dotProduct, Fin.sum_univ_three]
    norm_num [means, dotProduct, Fin.sum_univ_three] at this
    linarith
  · refine fun hε => ⟨![2, 0, 7], fun z => le_trans ?_ hε⟩
    rw [firstStage_mul]
    fin_cases z <;> norm_num [means, abs_le]

/-- The sharp identified set of the contrast when the data fit the model. -/
theorem contrast_identifiedSet {ε : ℝ} (hε : 1 / 2 ≤ ε) :
    identifiedSet (models ε) (fun m => firstStage.mulVecLin m.1 + m.2)
      (fun m => total ![-1, 0, 1] m.1) means = Set.Icc (6 - 4 * ε) (4 + 4 * ε) := by
  ext t
  constructor
  · intro ht
    have hb (q : Fin 3 → ℝ) (hq : q ᵥ* firstStage = ![-1, 0, 1]) :=
      abs_dotProduct_sub_le_of_mem_identifiedSet (r := fun _ => ε) (w := q)
        (fun b => by rw [mulVecLin_apply, dotProduct_mulVec, hq]; rfl) ht
    have h₁ := hb ![-2, 2, 0] ((vecMul_firstStage_eq_iff _).mpr (by norm_num))
    have h₂ := hb ![-2, 0, 2] ((vecMul_firstStage_eq_iff _).mpr (by norm_num))
    simp only [means, dotProduct, Fin.sum_univ_three, Matrix.cons_val, abs_neg, abs_two, abs_zero,
      abs_le] at h₁ h₂
    exact ⟨by linarith [h₂.2], by linarith [h₁.1]⟩
  · rintro ⟨hl, hu⟩
    refine (mem_identifiedSet_instrument_iff _ _ _ (fun _ => ε) t
      ((exists_fit_iff ε).mpr hε)).mpr fun q hq => ?_
    obtain ⟨h₀, h₁⟩ := (vecMul_firstStage_eq_iff q).mp hq
    have hq₁ : q 1 = 2 - q 2 := by linarith
    simp only [means, dotProduct, Fin.sum_univ_three, h₀, hq₁, Matrix.cons_val]
    rw [abs_le]
    rw [abs_neg, abs_two]
    constructor <;> rcases abs_cases (2 - q 2) with ⟨h₂, _⟩ | ⟨h₂, _⟩ <;>
      rcases abs_cases (q 2) with ⟨h₃, _⟩ | ⟨h₃, _⟩ <;> rw [h₂, h₃] <;> nlinarith

/-- Every single choice of weights gives an interval with radius at least `4 * ε`, so length at
least `8 * ε`. The sharp interval has length `8 * ε - 2`. -/
theorem four_mul_le_radius {ε : ℝ} (hε : 0 ≤ ε) (q : Fin 3 → ℝ)
    (hq : q ᵥ* firstStage = ![-1, 0, 1]) : 4 * ε ≤ ∑ z, |q z| * ε := by
  obtain ⟨h₀, h₁⟩ := (vecMul_firstStage_eq_iff q).mp hq
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ hε
  simp only [Fin.sum_univ_three, h₀, abs_neg, Nat.abs_ofNat]
  linarith [le_abs_self (q 1), le_abs_self (q 2)]

/-- The first instrument is valid. At the other two values the direct effect lies in
`[0, δ]`. One linear combination eliminates the common structural mean and leaves a
difference of one, so feasibility requires an allowance of at least one. -/
theorem exists_oneSided_fit_iff {δ : ℝ} (hδ : 0 ≤ δ) :
    (∃ h : Fin 3 → ℝ, means - firstStage.mulVecLin h ∈ Set.Icc 0 ![0, δ, δ]) ↔ 1 ≤ δ := by
  have hu : (0 : Fin 3 → ℝ) ≤ ![0, δ, δ] := by
    intro i
    fin_cases i <;> simp [hδ]
  constructor
  · intro hf
    have hc := (exists_sub_mem_Icc_iff_forall_dotProduct
      (A := firstStage.mulVecLin) (p := means) hu).mp hf ![0, -1, 1] fun h ↦ by
        rw [mulVecLin_apply, firstStage_mul]
        simp [dotProduct, Fin.sum_univ_three]
    have hn : -δ ≤ 0 := neg_nonpos.mpr hδ
    have hbound := hc.2
    simp [means, dotProduct, Fin.sum_univ_three, max_eq_left hn, max_eq_right hδ] at hbound
    linarith only [hbound]
  · intro h
    refine ⟨![2, 0, 6], ?_⟩
    rw [mulVecLin_apply, firstStage_mul]
    constructor <;> intro i <;> fin_cases i <;> norm_num [means] <;> linarith

/-- Directional violations give the interval `[6 - 2δ, 4]`. Below the fit threshold this
interval is empty. At the threshold it identifies the contrast despite the redundant rows. -/
theorem oneSided_contrast_identifiedSet {δ : ℝ} (hδ : 0 ≤ δ) :
    identifiedSet (Set.univ ×ˢ Set.Icc 0 ![0, δ, δ])
        (fun m ↦ firstStage.mulVecLin m.1 + m.2) (fun m ↦ total ![-1, 0, 1] m.1) means =
      Set.Icc (6 - 2 * δ) 4 := by
  have hu : (0 : Fin 3 → ℝ) ≤ ![0, δ, δ] := by
    intro i
    fin_cases i <;> simp [hδ]
  ext t
  constructor
  · intro ht
    have hb (q : Fin 3 → ℝ) (hq : q ᵥ* firstStage = ![-1, 0, 1]) :=
      ((mem_identifiedSet_Icc_iff_and (A := firstStage.mulVecLin)
        (L := total ![-1, 0, 1]) (p := means) (t := t) hu).mp ht).2 q
          (fun b ↦ by rw [mulVecLin_apply, dotProduct_mulVec, hq]; rfl)
    have h₁ := (hb ![-2, 2, 0] ((vecMul_firstStage_eq_iff _).mpr (by norm_num))).1
    have h₂ := (hb ![-2, 0, 2] ((vecMul_firstStage_eq_iff _).mpr (by norm_num))).2
    have hn : 0 ≤ 2 * δ := mul_nonneg zero_le_two hδ
    norm_num [means, dotProduct, Fin.sum_univ_three, min_eq_left hn, max_eq_right hn] at h₁ h₂
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hl, hu'⟩
    refine mem_identifiedSet_add_error.mpr ⟨![2, 0, t + 2], ?_, ?_⟩
    · rw [mulVecLin_apply, firstStage_mul]
      constructor <;> intro i <;> fin_cases i <;> norm_num [means] <;> linarith
    · norm_num [total_apply, Fin.sum_univ_three]

end MathEconLib.Examples.Econometrics.SharpInstrumentSensitivity
