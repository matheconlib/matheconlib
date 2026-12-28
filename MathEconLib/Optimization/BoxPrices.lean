/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.FiniteLP
import Mathlib.Tactic.Linarith

/-!
# Resource prices with individual activity limits

Apply finite LP duality to a linear objective (possibly a marginal value at a
nonlinear optimum). Eliminate the cap multipliers to obtain one-sided tests
at each coordinate. No interior feasible point or row independence is required.
-/

@[expose] public section

namespace MathEconLib.Optimization.FiniteLP

variable {I R : Type*} [Fintype I] [Fintype R] {A : Matrix R I ℝ}
  {b p : R → ℝ} {c x u : I → ℝ}

/-- At equal bills every row and column has zero complementary slack. -/
theorem tight_at_equality (hx : Feasible A b x) (hp : Covers A c p)
    (h : dotProduct b p ≤ dotProduct c x) :
    (∀ r, p r * (b r - A.mulVec x r) = 0) ∧
    (∀ i, x i * (A.transpose.mulVec p i - c i) = 0) := by
  have hr := fun r (_ : r ∈ Finset.univ) ↦
    mul_nonneg (hp.1 r) (sub_nonneg.mpr (hx.2 r))
  have hi := fun i (_ : i ∈ Finset.univ) ↦
    mul_nonneg (hx.1 i) (sub_nonneg.mpr (hp.2 i))
  have he : dotProduct p (b - A.mulVec x) + dotProduct x (A.transpose.mulVec p - c) ≤ 0 := by
    rw [dotProduct_sub, dotProduct_sub, dotProduct_comm p, dotProduct_comm p,
      dotProduct_comm x, accounting, dotProduct_comm x]
    linarith
  simp only [dotProduct, Pi.sub_apply] at he
  constructor
  · exact fun r ↦ (Finset.sum_eq_zero_iff_of_nonneg hr).mp
      (by linarith [Finset.sum_nonneg hr, Finset.sum_nonneg hi]) r (Finset.mem_univ _)
  · exact fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg hi).mp
      (by linarith [Finset.sum_nonneg hr, Finset.sum_nonneg hi]) i (Finset.mem_univ _)

/-- An optimal capped plan admits resource prices. A positive activity covers
its resource bill and an expandable activity earns at most that bill. -/
theorem box_prices (hx : Feasible A b x) (hu : x ≤ u)
    (hm : ∀ y, Feasible A b y → y ≤ u → dotProduct c y ≤ dotProduct c x) :
    ∃ p : R → ℝ, 0 ≤ p ∧ (∀ r, p r * (b r - A.mulVec x r) = 0) ∧
      ∀ i, (x i < u i → c i ≤ A.transpose.mulVec p i) ∧
        (0 < x i → A.transpose.mulVec p i ≤ c i) := by
  classical
  let B : Matrix (R ⊕ I) I ℝ := Matrix.of (Sum.elim (fun r ↦ A r) (fun i ↦ Pi.single i 1))
  let d := Sum.elim b u
  have hf (z : I → ℝ) : Feasible B d z ↔ Feasible A b z ∧ z ≤ u := by
    have e (i : I) : B.mulVec z (.inr i) = z i := by
      change dotProduct (Pi.single i (1 : ℝ)) z = z i
      rw [single_dotProduct, one_mul]
    exact ⟨fun h ↦ ⟨⟨h.1, fun r ↦ h.2 (.inl r)⟩, fun i ↦ e i ▸ h.2 (.inr i)⟩,
      fun h ↦ ⟨h.1.1, Sum.rec (fun r ↦ h.1.2 r) (fun i ↦ (e i).le.trans (h.2 i))⟩⟩
  have hb := (hf x).mpr ⟨hx, hu⟩
  obtain ⟨q, hq, he⟩ := prices hb fun y hy ↦ (hm y) ((hf y).mp hy).1 ((hf y).mp hy).2
  obtain ⟨hr, hi⟩ := tight_at_equality hb hq he
  let p := fun r ↦ q (.inl r)
  refine ⟨p, fun r ↦ hq.1 (.inl r), fun r ↦ hr (.inl r), fun i ↦ ?_⟩
  have ec : B.transpose.mulVec q i = A.transpose.mulVec p i + q (.inr i) := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, B, p, Pi.single_apply]
  constructor
  · intro hl
    have hz := hr (.inr i)
    change q (.inr i) * (u i - dotProduct (Pi.single i (1 : ℝ)) x) = 0 at hz
    rw [single_dotProduct, one_mul] at hz
    rw [(mul_eq_zero.mp hz).resolve_right (sub_pos.mpr hl).ne', add_zero] at ec
    exact (hq.2 i).trans ec.le
  · intro hl
    have hz := sub_eq_zero.mp ((mul_eq_zero.mp (hi i)).resolve_left hl.ne')
    rw [ec] at hz
    linarith [hq.1 (.inr i)]

end MathEconLib.Optimization.FiniteLP
