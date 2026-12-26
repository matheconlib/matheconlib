/-
Copyright (c) 2026 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

public import MathEconLib.Probability.FinDist.SupportedCoupling
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Which outcome laws can a type law and a relation produce?

The first section pins the statements of the three public theorems. The others apply them.

* Two equally likely types with disjoint menus: a law can satisfy the inequality for every single
  outcome and fail the inequality for a pair.
* A type of zero mass may have no permitted outcome. A type of positive mass may not.
* One type with two permitted outcomes: random selection reaches the uniform law, and no
  deterministic selection does.
  The mixture of the two deterministic selections gives the same coupling.
* Dominance on a preorder that is not linear yields an ordered coupling. Two sure outcomes that are
  not comparable have none.
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLibTest.SupportedCoupling

/-! ### Statements of the public theorems -/

section Pins

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

example {μ : FinDist α} {ν : FinDist β} {R : α → β → Prop} [DecidableRel R] :
    (∃ γ : FinDist (α × β), γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν ∧
        ∀ a b, 0 < γ (a, b) → R a b) ↔
      ∀ B : Finset β, ∑ b ∈ B, ν b ≤ ∑ a with ∃ b ∈ B, R a b, μ a :=
  FinDist.exists_supported_coupling_iff_sum_le

example {μ : FinDist α} {ν : FinDist β} {R : α → β → Prop} [DecidableRel R] :
    (∃ γ : FinDist (α × β), γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν ∧
        ∀ a b, 0 < γ (a, b) → R a b) ↔
      FiniteMixture.IsMixture
        (fun f : {f : α → β // ∀ a, 0 < μ a → R a (f a)} ↦ (μ.map f.1).pmf) ν.pmf :=
  FinDist.exists_supported_coupling_iff_isMixture

example [Preorder α] [MeasurableSpace α] [MeasurableSingletonClass α] {p q : FinDist α} :
    MathEconLib.StochasticLE p.toMeasure q.toMeasure ↔
      ∃ γ : FinDist (α × α), γ.map Prod.fst = p ∧ γ.map Prod.snd = q ∧
        ∀ a b, 0 < γ (a, b) → a ≤ b :=
  FinDist.stochasticLE_toMeasure_iff_exists_coupling

end Pins

/-! ### Inequalities for single outcomes are not enough -/

/-- Type `false` may have outcome `0` or `1`, and type `true` may have outcome `2` or `3`. -/
def menu (t : Bool) (y : Fin 4) : Prop := if t then 2 ≤ y else y ≤ 1

instance : DecidableRel menu := fun t y ↦ by unfold menu; infer_instance

/-- Outcomes `0` and `1` with probability one half each. -/
noncomputable def lowOutcomes : FinDist (Fin 4) :=
  ⟨![1 / 2, 1 / 2, 0, 0], by
    constructor
    · intro y; fin_cases y <;> norm_num
    · norm_num [Fin.sum_univ_four]⟩

theorem lowOutcomes_apply (y : Fin 4) : lowOutcomes y = ![1 / 2, 1 / 2, 0, 0] y := rfl

/-- Every single outcome satisfies its inequality. -/
example (y : Fin 4) :
    ∑ b ∈ {y}, lowOutcomes b ≤ ∑ t with ∃ b ∈ ({y} : Finset (Fin 4)), menu t b,
      (FinDist.uniform : FinDist Bool) t := by
  rw [Finset.sum_filter, Fintype.sum_bool]
  fin_cases y <;> norm_num [lowOutcomes_apply, menu]

/-- The pair `{0, 1}` violates its inequality, so no supported coupling exists. -/
example : ¬ ∃ γ : FinDist (Bool × Fin 4), γ.map Prod.fst = FinDist.uniform ∧
    γ.map Prod.snd = lowOutcomes ∧ ∀ t y, 0 < γ (t, y) → menu t y := by
  rw [FinDist.exists_supported_coupling_iff_sum_le]
  intro h
  have h1 := h {0, 1}
  rw [Finset.sum_filter, Fintype.sum_bool] at h1
  norm_num [lowOutcomes_apply, menu] at h1

/-! ### Types without a permitted outcome -/

/-- Type `true` has mass zero and no permitted outcome. The coupling still exists. -/
example : ∃ γ : FinDist (Bool × Unit), γ.map Prod.fst = FinDist.pure false ∧
    γ.map Prod.snd = FinDist.pure () ∧ ∀ t y, 0 < γ (t, y) → t = false := by
  rw [FinDist.exists_supported_coupling_iff_sum_le (R := fun t _ ↦ t = false)]
  intro B
  rcases B.eq_empty_or_nonempty with rfl | ⟨⟨⟩, hB⟩
  · simp
  · rw [show B = {()} from Finset.eq_singleton_iff_unique_mem.2 ⟨hB, fun _ _ ↦ rfl⟩]
    simp

/-- If the type without a permitted outcome has positive mass, no outcome law is compatible. -/
example (ν : FinDist Unit) : ¬ ∃ γ : FinDist (Bool × Unit), γ.map Prod.fst = FinDist.uniform ∧
    γ.map Prod.snd = ν ∧ ∀ t y, 0 < γ (t, y) → t = false := by
  rw [FinDist.exists_supported_coupling_iff_sum_le (R := fun t _ ↦ t = false)]
  intro h
  have h1 := h Finset.univ
  rw [show ∑ b, ν b = 1 from ν.sum_one, Finset.sum_filter, Fintype.sum_bool] at h1
  norm_num at h1

/-! ### Random and deterministic selection -/

/-- One type may have either of two outcomes. Random selection produces the uniform law. -/
example : ∃ γ : FinDist (Unit × Bool), γ.map Prod.fst = FinDist.pure () ∧
    γ.map Prod.snd = FinDist.uniform ∧ ∀ t y, 0 < γ (t, y) → True := by
  rw [FinDist.exists_supported_coupling_iff_sum_le (R := fun _ _ ↦ True)]
  intro B
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp
  · have h1 : ∑ b ∈ B, (FinDist.uniform : FinDist Bool) b ≤ 1 :=
      (Finset.sum_le_univ_sum_of_nonneg FinDist.uniform.nonneg).trans_eq FinDist.uniform.sum_one
    simpa [Finset.sum_filter, hB.exists_mem] using h1

/-- The same coupling from the mixture criterion: draw one of the two deterministic selections with
equal probability. -/
example : ∃ γ : FinDist (Unit × Bool), γ.map Prod.fst = FinDist.pure () ∧
    γ.map Prod.snd = FinDist.uniform ∧ ∀ t y, 0 < γ (t, y) → True := by
  rw [FinDist.exists_supported_coupling_iff_isMixture (R := fun _ _ ↦ True)]
  refine ⟨(FinDist.uniform : FinDist Bool).map fun b ↦ ⟨fun _ ↦ b, fun _ _ ↦ trivial⟩, fun y ↦ ?_⟩
  have h := FinDist.expect_map (FinDist.uniform : FinDist Bool)
    (fun b ↦ (⟨fun _ ↦ b, fun _ _ ↦ trivial⟩ :
      {f : Unit → Bool // ∀ a, 0 < (FinDist.pure () : FinDist Unit) a → True}))
    fun f ↦ ((FinDist.pure ()).map f.1).pmf y
  simp only [FinDist.expect_eq_sum, smul_eq_mul] at h
  rw [h]
  cases y <;> norm_num [FinDist.map_apply]

/-- No deterministic selection does. -/
example (f : Unit → Bool) : (FinDist.pure ()).map f ≠ FinDist.uniform := by
  intro h
  have h1 := congrArg (fun d ↦ d.pmf (f ())) h
  norm_num [FinDist.map_apply] at h1

/-! ### Ordered couplings beyond linear orders -/

/-- Moving from the bottom of `Bool × Bool` to a fair draw between its two incomparable middle
elements is an improvement, so it can be carried out by moving every unit of mass upward. -/
example [MeasurableSpace (Bool × Bool)] [MeasurableSingletonClass (Bool × Bool)] :
    ∃ γ : FinDist ((Bool × Bool) × (Bool × Bool)),
      γ.map Prod.fst = FinDist.pure (false, false) ∧
      γ.map Prod.snd = (FinDist.uniform : FinDist Bool).map (fun b ↦ (b, !b)) ∧
      ∀ a b, 0 < γ (a, b) → a ≤ b := by
  rw [← FinDist.stochasticLE_toMeasure_iff_exists_coupling,
    FinDist.stochasticLE_toMeasure_iff_expect_le]
  intro u hu
  rw [FinDist.expect_pure, FinDist.expect_map]
  calc u (false, false) = (FinDist.uniform : FinDist Bool).expect fun _ ↦ u (false, false) :=
        (FinDist.expect_const _ _).symm
    _ ≤ _ := FinDist.expect_mono _ _ _ fun b ↦ hu ⟨Bool.false_le _, Bool.false_le _⟩

/-- The two middle elements are not comparable, so moving a unit of mass from one to the other is
not an upward move. -/
example : ¬ ∃ γ : FinDist ((Bool × Bool) × (Bool × Bool)),
    γ.map Prod.fst = FinDist.pure (true, false) ∧
      γ.map Prod.snd = FinDist.pure (false, true) ∧ ∀ a b, 0 < γ (a, b) → a ≤ b := by
  let : MeasurableSpace (Bool × Bool) := ⊤
  rw [← FinDist.stochasticLE_toMeasure_iff_exists_coupling,
    FinDist.stochasticLE_toMeasure_pure_iff]
  decide

end MathEconLibTest.SupportedCoupling
