/-
Copyright (c) 2026 Bolton Bailey, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey, Bo Cowgill
-/
module

public import MathEconLib.ForMathlib.WeightedSum
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Weighted-sum comparisons without normalization

Pin the generic characterization and apply it directly to unnormalized weights. With zero total
weight, the support condition holds vacuously even for a nonconstant function, and the
characterization still gives the weighted-sum comparison: every comparison weight of total zero
vanishes. With total weight two, weights on the maximizer pass and weights on a nonmaximizer fail,
with no division by the total. The strict comparison tests
also cover weights supported at a single strict outcome, with reversed payoffs at null terms.
-/

@[expose] public noncomputable section

namespace MathEconLibTest.ForMathlib.WeightedSum

/-! ## Interface pins -/

example {ι : Type*} [Fintype ι] {f g : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, g i ≤ 0)
    (h : ∑ i, f i = ∑ i, g i) : ∑ i, f i = 0 :=
  Fintype.sum_eq_zero_of_sum_eq_sum_of_nonneg_of_nonpos hf hg h

example {ι : Type*} [Fintype ι] {f g : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, g i ≤ 0)
    (h : ∑ i, f i = ∑ i, g i) (i : ι) : f i = 0 :=
  Fintype.eq_zero_of_sum_eq_sum_of_nonneg_of_nonpos_left hf hg h i

example {ι : Type*} [Fintype ι] {f g : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, g i ≤ 0)
    (h : ∑ i, f i = ∑ i, g i) (i : ι) : g i = 0 :=
  Fintype.eq_zero_of_sum_eq_sum_of_nonneg_of_nonpos_right hf hg h i

example {α : Type*} [Fintype α] {v f : α → ℝ} (hv : ∀ a, 0 ≤ v a) {a₀ : α}
    (hf : ∀ a, f a ≤ f a₀) : ∑ a, v a * f a ≤ (∑ a, v a) * f a₀ :=
  Fintype.sum_mul_le_sum_mul_of_forall_le hv hf

example {α : Type*} [Fintype α] {w v f : α → ℝ} (hv : ∀ a, 0 ≤ v a)
    (hsum : ∑ a, v a = ∑ a, w a) (h : ∀ a, 0 < w a → ∀ b, f b ≤ f a) :
    ∑ a, v a * f a ≤ ∑ a, w a * f a :=
  Fintype.sum_mul_le_sum_mul_of_forall_pos_le hv hsum h

example {α : Type*} [Fintype α] {w f : α → ℝ} (hw : ∀ a, 0 ≤ w a)
    (h : ∀ v : α → ℝ, (∀ a, 0 ≤ v a) → ∑ a, v a = ∑ a, w a →
      ∑ a, v a * f a ≤ ∑ a, w a * f a)
    {a : α} (ha : 0 < w a) (b : α) : f b ≤ f a :=
  Fintype.le_of_pos_of_forall_sum_mul_le hw h ha b

example {α : Type*} [Fintype α] {w f : α → ℝ} (hw : ∀ a, 0 ≤ w a) :
    (∀ a, 0 < w a → ∀ b, f b ≤ f a) ↔
      ∀ v : α → ℝ, (∀ a, 0 ≤ v a) → ∑ a, v a = ∑ a, w a →
        ∑ a, v a * f a ≤ ∑ a, w a * f a :=
  Fintype.forall_pos_le_iff_forall_sum_mul_le hw

example {α V : Type*} [AddCommMonoid V] [Module ℝ V]
    [PartialOrder V] [IsOrderedAddMonoid V] [PosSMulMono ℝ V]
    (s : Finset α) (w : α → ℝ) {f g : α → V}
    (hw : ∀ a ∈ s, 0 ≤ w a) (hle : ∀ a ∈ s, 0 < w a → f a ≤ g a) :
    (∑ a ∈ s, w a • f a) < (∑ a ∈ s, w a • g a) ↔
      ∃ a ∈ s, 0 < w a ∧ f a < g a :=
  Finset.sum_smul_lt_sum_smul_iff_of_le_on_pos s w hw hle

/-! ## Zero total weight -/

/-- A nonconstant function on three outcomes. -/
noncomputable def f : Fin 3 → ℝ := ![0, 1, 2]

/-- Zero weights are supported on maximizers of `f`, vacuously. -/
example : ∀ a, 0 < (0 : Fin 3 → ℝ) a → ∀ b, f b ≤ f a := by
  intro a ha
  simp at ha

/-- With zero total weight, the characterization gives the weighted-sum comparison directly: every
nonnegative comparison weight of total zero earns at most zero. -/
example : ∀ v : Fin 3 → ℝ, (∀ a, 0 ≤ v a) → ∑ a, v a = ∑ a, (0 : Fin 3 → ℝ) a →
    ∑ a, v a * f a ≤ ∑ a, (0 : Fin 3 → ℝ) a * f a :=
  (Fintype.forall_pos_le_iff_forall_sum_mul_le fun _ ↦ le_rfl).1 fun a ha ↦ by simp at ha

/-- The same comparison through the forward direction, for a concrete comparison weight. -/
example : ∑ a, (0 : Fin 3 → ℝ) a * f a ≤ ∑ a, (0 : Fin 3 → ℝ) a * f a :=
  Fintype.sum_mul_le_sum_mul_of_forall_pos_le (fun _ ↦ le_rfl) rfl fun a ha ↦ by simp at ha

/-! ## Unnormalized positive total weight -/

/-- Total weight two on the maximizer of `f`. -/
noncomputable def onMax : Fin 3 → ℝ := ![0, 0, 2]

/-- Total weight two on a nonmaximizer of `f`. -/
noncomputable def onMin : Fin 3 → ℝ := ![2, 0, 0]

/-- Weight two on the maximizer earns the most among nonnegative weights of total two. -/
example (v : Fin 3 → ℝ) (hv : ∀ a, 0 ≤ v a) (hsum : ∑ a, v a = ∑ a, onMax a) :
    ∑ a, v a * f a ≤ ∑ a, onMax a * f a := by
  refine Fintype.sum_mul_le_sum_mul_of_forall_pos_le hv hsum fun a ha b ↦ ?_
  fin_cases a <;> fin_cases b <;> norm_num [onMax, f] at *

/-- Weight two on a nonmaximizer does not earn the most: the reverse direction applies to the
unnormalized weights. -/
example : ¬∀ v : Fin 3 → ℝ, (∀ a, 0 ≤ v a) → ∑ a, v a = ∑ a, onMin a →
    ∑ a, v a * f a ≤ ∑ a, onMin a * f a := by
  intro h
  have := Fintype.le_of_pos_of_forall_sum_mul_le
    (fun a ↦ by fin_cases a <;> norm_num [onMin]) h (a := 0) (by norm_num [onMin]) 2
  norm_num [f] at this

/-! ## Strict comparison with fixed weights -/

/-- Zero weights cannot give a strict comparison, even with different payoffs. -/
example : ¬ ((∑ a : Fin 3, (0 : ℝ) • f a) < ∑ a : Fin 3, (0 : ℝ) • (1 - f a)) := by
  rw [Finset.sum_smul_lt_sum_smul_iff_of_le_on_pos Finset.univ (fun _ ↦ (0 : ℝ))
    (fun _ _ ↦ le_rfl) (fun _ _ h ↦ (lt_irrefl _ h).elim)]
  simp

/-- Weight two at a strict witness gives strict comparison despite reversals at null terms. -/
example : (∑ a, onMin a • f a) < ∑ a, onMin a • (1 - f a) := by
  refine (Finset.sum_smul_lt_sum_smul_iff_of_le_on_pos (f := f) (g := fun a ↦ 1 - f a)
    Finset.univ onMin (fun a _ ↦ by fin_cases a <;> norm_num [onMin])
    (fun a _ ha ↦ by fin_cases a <;> norm_num [onMin, f] at *)).mpr ?_
  exact ⟨0, Finset.mem_univ 0, by norm_num [onMin], by norm_num [f]⟩

end MathEconLibTest.ForMathlib.WeightedSum
