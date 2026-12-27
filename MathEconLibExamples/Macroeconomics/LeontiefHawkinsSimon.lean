/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Macroeconomics.LeontiefElimination
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Hawkins–Simon by one-sector extensions

A productive principal block can be enlarged by one sector exactly when
the enlarged net determinant is positive. Thus one nested chain suffices.
-/

@[expose] public section

namespace MathEconLibExamples.Leontief

open Matrix

universe u
variable {I J : Type u} [Fintype I] [Fintype J] {A : Matrix I I ℝ}

/-- Restrict the surplus witness to any principal subsystem. -/
theorem productive_principal (ha : ∀ i j, 0 ≤ A i j) (hp : Productive A)
    (f : J → I) (hf : Function.Injective f) : Productive (A.submatrix f f) := by
  classical
  obtain ⟨w, hw, hs⟩ := hp
  refine ⟨w ∘ f, fun j ↦ hw (f j), fun j ↦ lt_of_le_of_lt ?_ (hs (f j))⟩
  have h := Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.image f)
    (f := fun i ↦ A (f j) i * w i) (fun i ↦ mul_nonneg (ha _ _) (hw i).le)
  rw [Finset.sum_image hf.injOn] at h
  exact h

private theorem scalar_test (M : Matrix Unit Unit ℝ) :
    Productive M ↔ 0 < (1 - M).det := by
  rw [det_unique, Matrix.sub_apply, one_apply_eq, sub_pos]
  constructor
  · rintro ⟨w, hw, hs⟩
    have h := hs ()
    simp [mulVec, dotProduct] at h
    exact lt_of_mul_lt_mul_right (by simpa using h : M () () * w () < 1 * w ()) (hw ()).le
  · intro h
    refine ⟨1, fun _ ↦ zero_lt_one, fun i ↦ ?_⟩
    simpa [mulVec, dotProduct] using h

variable [DecidableEq J]

/-- One more determinant suffices after the previous block is certified. -/
theorem extend_principal {E : Matrix Unit Unit ℝ} {B : Matrix Unit J ℝ}
    {C : Matrix J Unit ℝ} {D : Matrix J J ℝ}
    (he : ∀ i j, 0 ≤ E i j) (hb : ∀ i j, 0 ≤ B i j)
    (hc : ∀ i j, 0 ≤ C i j) (hd : ∀ i j, 0 ≤ D i j)
    (hp : Productive D) (hpos : 0 < (1 - D).det) :
    Productive (fromBlocks E B C D) ↔ 0 < (1 - fromBlocks E B C D).det := by
  let _ := ((inverse_iff hd).mp hp).1.invertible
  have h : 1 - fromBlocks E B C D = fromBlocks (1 - E) (-B) (-C) (1 - D) := by
    ext (i|i) (j|j) <;> simp [Matrix.one_apply]
  rw [eliminate_productive he hb hc hd, and_iff_right hp, scalar_test, h,
    det_fromBlocks₂₂, invOf_eq_nonsing_inv, Matrix.neg_mul, Matrix.neg_mul,
    Matrix.mul_neg, neg_neg, ← sub_add_eq_sub_sub, mul_pos_iff_of_pos_left hpos]

variable [DecidableEq I]

private theorem step (ha : ∀ i j, 0 ≤ A i j) (e : Unit ⊕ J ≃ I)
    (hp : Productive (A.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)))
    (hpos : 0 < (1 - A.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).det) :
    Productive A ↔ 0 < (1 - A).det := by
  let M := A.submatrix e e
  have h := extend_principal (E := M.toBlocks₁₁) (B := M.toBlocks₁₂)
    (C := M.toBlocks₂₁) (D := M.toBlocks₂₂)
    (fun _ _ ↦ ha _ _) (fun _ _ ↦ ha _ _) (fun _ _ ↦ ha _ _) (fun _ _ ↦ ha _ _) hp hpos
  rw [fromBlocks_toBlocks] at h
  have he : (1 - M).det = (1 - A).det := by
    rw [← det_submatrix_equiv_self e (1 - A)]
    have hh : (1 - A).submatrix e e = (1 : Matrix I I ℝ).submatrix e e - M := rfl
    rw [hh, submatrix_one_equiv]
  rw [he] at h
  refine Iff.trans ?_ h
  refine ⟨fun p ↦ productive_principal ha p e e.injective, fun p ↦ ?_⟩
  simpa [M, submatrix_submatrix] using
    productive_principal (A := M) (fun _ _ ↦ ha _ _) p e.symm e.symm.injective

private theorem induction_test (n : ℕ) (hcard : Fintype.card I ≤ n)
    (ha : ∀ i j, 0 ≤ A i j) :
    (Productive A → 0 < (1 - A).det) ∧
    ((∀ (K : Type u) [Fintype K] [DecidableEq K] (f : K → I),
      Function.Injective f → Nonempty K → 0 < (1 - A.submatrix f f).det) → Productive A) := by
  classical
  induction n generalizing I with
  | zero =>
    have := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hcard)
    exact ⟨fun _ ↦ by rw [det_isEmpty]; exact zero_lt_one,
      fun _ ↦ ⟨0, fun i ↦ isEmptyElim i, fun i ↦ isEmptyElim i⟩⟩
  | succ n ih =>
    cases isEmpty_or_nonempty I with
    | inl h => exact ih (by simp) ha
    | inr h =>
      let e : Unit ⊕ Fin (Fintype.card I - 1) ≃ I :=
        Fintype.equivOfCardEq (by
          rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
          have := Fintype.card_pos (α := I)
          omega)
      let K := ULift.{u} (Fin (Fintype.card I - 1))
      let g : Unit ⊕ K ≃ I := (Equiv.sumCongr (Equiv.refl _) Equiv.ulift).trans e
      let f : K → I := g ∘ Sum.inr
      have hf : Function.Injective f := g.injective.comp Sum.inr_injective
      have hk : Fintype.card K ≤ n := by simp [K]; omega
      have hi := ih (A := A.submatrix f f) hk (fun _ _ ↦ ha _ _)
      constructor
      · intro hp
        have p := productive_principal ha hp f hf
        exact (step ha g p (hi.1 p)).mp hp
      · intro hm
        have p := hi.2 fun L _ _ l hl hne ↦ hm L (f ∘ l) (hf.comp hl) hne
        apply (step ha g p (hi.1 p)).mpr
        simpa using hm I id Function.injective_id h

/-- The Hawkins–Simon test, with arbitrary injective indexing of each
nonempty principal submatrix. -/
theorem hawkins_simon (ha : ∀ i j, 0 ≤ A i j) :
    Productive A ↔ ∀ (K : Type u) [Fintype K] [DecidableEq K] (f : K → I),
      Function.Injective f → Nonempty K → 0 < (1 - A.submatrix f f).det := by
  refine ⟨?_, (induction_test _ le_rfl ha).2⟩
  intro hp K _ _ f hf _
  exact (induction_test _ le_rfl (A := A.submatrix f f) (fun _ _ ↦ ha _ _)).1
    (productive_principal ha hp f hf)

end MathEconLibExamples.Leontief
