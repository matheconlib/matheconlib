/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (with AI assistance)
-/
import Mathlib.Data.Set.Card

/-!
# Stable contract size: a signed accounting identity

The one-to-one overlap inequality is Theorem 3 of Gutin, Neary, and Yeo,
*Note on the size of a stable matching* (arXiv:2505.24637).
The statement here accounts separately for full-menu refusals, incumbent
abandonments and menu size changes. The signed identity is valid even
without economic assumptions. Mathematical priority is not asserted.
-/

namespace MathEconLib.Matching.ContractSlack

universe u
variable {C : Type u}

private theorem splitCount (A B : Set C) (hA : A.Finite) :
    (A \ B).ncard + (A ∩ B).ncard = A.ncard := by
  have h : A \ B = A \ (A ∩ B) := by
    ext x
    simp only [Set.mem_sdiff,Set.mem_inter_iff]
    tauto
  have hs : A ∩ B ⊆ A := Set.inter_subset_left
  rw [h,Set.ncard_sdiff hs (hA.subset hs)]
  have hh := Set.ncard_le_ncard hs hA
  omega

/-- Refusals, abandonment and signed demand changes balance exactly.
The correction on the left counts new contracts accepted by both sides. -/
theorem signed_balance (X Y P Q : Set C) (hX : X.Finite) (hY : Y.Finite)
    (hP : P ⊆ X ∪ Y) (hQ : Q ⊆ X ∪ Y) :
    2 * (X.ncard : ℤ) + (((P ∩ Q) \ X).ncard : ℤ) =
      (Y.ncard : ℤ) + (X ∩ Y).ncard + ((Y \ X) \ (P ∪ Q)).ncard +
      (X \ P).ncard + (X \ Q).ncard +
      ((P.ncard : ℤ) - Y.ncard) + ((Q.ncard : ℤ) - Y.ncard) := by
  have hp := splitCount P X ((hX.union hY).subset hP)
  have hq := splitCount Q X ((hX.union hY).subset hQ)
  have hxp := splitCount X P hX
  have hxq := splitCount X Q hX
  have hy := splitCount Y X hY
  have hnew : (P ∪ Q) \ X ⊆ Y \ X := by
    rintro a ⟨ha, hx⟩
    have hh := Set.union_subset hP hQ ha
    exact ⟨hh.resolve_left hx,hx⟩
  have hrest : (Y \ X) \ (P ∪ Q) = (Y \ X) \ ((P ∪ Q) \ X) := by
    ext a
    simp only [Set.mem_sdiff]
    tauto
  have hcount := Set.ncard_sdiff hnew ((hY.subset Set.sdiff_subset).subset hnew)
  have hynew := Set.ncard_le_ncard hnew (hY.subset Set.sdiff_subset)
  have hu := Set.ncard_union_add_ncard_inter (P \ X) (Q \ X)
    (((hX.union hY).subset hP).subset Set.sdiff_subset)
    (((hX.union hY).subset hQ).subset Set.sdiff_subset)
  have hi : (P \ X) ∩ (Q \ X) = (P ∩ Q) \ X := by
    ext a
    simp only [Set.mem_sdiff,Set.mem_inter_iff]
    tauto
  rw [hi,← Set.union_sdiff_distrib] at hu
  rw [← hrest] at hcount
  rw [Set.inter_comm P X] at hp
  rw [Set.inter_comm Q X] at hq
  rw [Set.inter_comm Y X] at hy
  omega

/-- Exact nonnegative accounting under the two demand comparisons and no
jointly accepted new contract. No individual rationality of X is needed. -/
theorem nonnegative_balance (X Y P Q : Set C) (hX : X.Finite) (hY : Y.Finite)
    (hP : P ⊆ X ∪ Y) (hQ : Q ⊆ X ∪ Y)
    (hBP : Y.ncard ≤ P.ncard) (hSQ : Y.ncard ≤ Q.ncard)
    (hno : (P ∩ Q) \ X = ∅) :
    2 * X.ncard = Y.ncard + (X ∩ Y).ncard + ((Y \ X) \ (P ∪ Q)).ncard +
      (X \ P).ncard + (X \ Q).ncard + (P.ncard-Y.ncard) + (Q.ncard-Y.ncard) := by
  have hh := signed_balance X Y P Q hX hY hP hQ
  rw [hno,Set.ncard_empty] at hh
  omega

/-- The bound retains both incumbent abandonment terms and the joint-refusal term. -/
theorem refined_bound (X Y P Q : Set C) (hX : X.Finite) (hY : Y.Finite)
    (hP : P ⊆ X ∪ Y) (hQ : Q ⊆ X ∪ Y)
    (hBP : Y.ncard ≤ P.ncard) (hSQ : Y.ncard ≤ Q.ncard)
    (hno : (P ∩ Q) \ X = ∅) :
    Y.ncard + (X ∩ Y).ncard + ((Y \ X) \ (P ∪ Q)).ncard +
      (X \ P).ncard + (X \ Q).ncard ≤ 2 * X.ncard := by
  have hh := nonnegative_balance X Y P Q hX hY hP hQ hBP hSQ hno
  omega

/-- Equality in the overlap bound has five independent zero-slack tests. -/
theorem equality_iff (X Y P Q : Set C) (hX : X.Finite) (hY : Y.Finite)
    (hP : P ⊆ X ∪ Y) (hQ : Q ⊆ X ∪ Y)
    (hBP : Y.ncard ≤ P.ncard) (hSQ : Y.ncard ≤ Q.ncard)
    (hno : (P ∩ Q) \ X = ∅) :
    Y.ncard + (X ∩ Y).ncard = 2 * X.ncard ↔
      ((Y \ X) \ (P ∪ Q)) = ∅ ∧ X ⊆ P ∧ X ⊆ Q ∧
      P.ncard = Y.ncard ∧ Q.ncard = Y.ncard := by
  have hD := Set.ncard_eq_zero (s := (Y \ X) \ (P ∪ Q))
    ((hY.subset Set.sdiff_subset).subset Set.sdiff_subset)
  have hA := Set.ncard_eq_zero (s := X \ P) (hX.subset Set.sdiff_subset)
  have hB := Set.ncard_eq_zero (s := X \ Q) (hX.subset Set.sdiff_subset)
  have hAP : (X \ P).ncard = 0 ↔ X ⊆ P := hA.trans Set.sdiff_eq_empty
  have hBQ : (X \ Q).ncard = 0 ↔ X ⊆ Q := hB.trans Set.sdiff_eq_empty
  rw [← hD,← hAP,← hBQ]
  have hh := nonnegative_balance X Y P Q hX hY hP hQ hBP hSQ hno
  omega

end MathEconLib.Matching.ContractSlack

#print axioms MathEconLib.Matching.ContractSlack.signed_balance
#print axioms MathEconLib.Matching.ContractSlack.nonnegative_balance
#print axioms MathEconLib.Matching.ContractSlack.refined_bound
#print axioms MathEconLib.Matching.ContractSlack.equality_iff
