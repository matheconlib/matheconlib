/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Tactic.NormNum

/-!
# Welfare lost by pruning a feature

Fix a report of the retained features. The discarded feature has conditional law `μ`,
and `u i a` is the conditional payoff from action `a` at discarded value `i`. After pruning,
the planner must use one action throughout the report. Agreement with a chosen optimal
policy gives a sharp worst-case bound. Exact safety only requires a common maximizer
on positive mass, even when the chosen policy breaks ties differently.

Variable selection in Ivakhnenko (1971), §IX, and joint coding and prediction in
Zhuravlev and Mukhamedgaliev (1976), §§2–4, motivate the question. The finite payoff
certificate here assumes known payoffs and laws.
-/

@[expose] public section

namespace MathEconLib.Examples.Decision.FeaturePruning

open MathEconLib.Probability

variable {I A : Type*} [Fintype I]

/-- Conditional welfare difference between a feature-dependent plan and a fixed action. -/
noncomputable def loss (μ : FinDist I) (u : I → A → ℝ) (f : I → A) (b : A) : ℝ :=
  μ.expect (fun i ↦ u i (f i)) - μ.expect (fun i ↦ u i b)

/-- Finite nonempty action sets admit both an informed and a pooled optimum. -/
theorem exists_plans [Finite A] [Nonempty A] (μ : FinDist I) (u : I → A → ℝ) :
    ∃ (f : I → A) (b : A), (∀ i a, u i a ≤ u i (f i)) ∧
      ∀ a, μ.expect (fun i ↦ u i a) ≤ μ.expect (fun i ↦ u i b) := by
  let _ := Fintype.ofFinite A
  have best (v : A → ℝ) : ∃ b, ∀ a, v a ≤ v b := by
    obtain ⟨b, _, hb⟩ := Finset.univ.exists_max_image v Finset.univ_nonempty
    exact ⟨b, fun a ↦ hb a (Finset.mem_univ a)⟩
  choose f hf using fun i ↦ best (u i)
  obtain ⟨b, hb⟩ := best (fun a ↦ μ.expect (fun i ↦ u i a))
  exact ⟨f, b, hf, hb⟩

/-- Exact safety test, allowing arbitrary tie breaking and zero-probability rows. -/
theorem loss_eq_zero_iff (μ : FinDist I) (u : I → A → ℝ) (f : I → A) (b : A)
    (hf : ∀ i a, u i a ≤ u i (f i)) :
    loss μ u f b = 0 ↔ ∀ i ∈ μ.support, ∀ a, u i a ≤ u i b := by
  constructor
  · intro h i hi a
    have he : μ.expect (fun j ↦ u j b - u j (f j)) = 0 := by
      rw [FinDist.expect_sub, sub_eq_zero]
      exact (sub_eq_zero.mp h).symm
    have hz := FinDist.eq_expect_of_pmf_pos_of_forall_le_expect
      (d := μ) (f := fun j ↦ u j b - u j (f j))
      (fun j ↦ (sub_nonpos.mpr (hf j b)).trans he.ge) (a := i)
      (Finset.mem_filter.mp hi).2
    rw [he] at hz
    exact (hf i a).trans (sub_eq_zero.mp hz).symm.le
  · intro h
    exact sub_eq_zero.mpr (le_antisymm
      (μ.expect_mono_of_support _ _ fun i hi ↦ h i hi (f i))
      (μ.expect_mono _ _ fun i ↦ hf i b))

variable [DecidableEq A]

/-- Exposure from protecting action class `a`. The stake can vary by row. -/
noncomputable def exposure (μ : FinDist I) (w : I → ℝ) (f : I → A) (a : A) : ℝ :=
  μ.expect (fun i ↦ if f i = a then 0 else w i)

/-- Protect any one class. Taking the least exposure gives the strongest certificate. -/
theorem loss_le_exposure (μ : FinDist I) (u : I → A → ℝ) (f : I → A) (b : A)
    (w : I → ℝ) (hw : ∀ i a, u i (f i) - u i a ≤ w i)
    (hb : ∀ a, μ.expect (fun i ↦ u i a) ≤ μ.expect (fun i ↦ u i b)) (a : A) :
    loss μ u f b ≤ exposure μ w f a := by
  unfold loss
  refine (sub_le_sub le_rfl (hb a)).trans ?_
  rw [← FinDist.expect_sub]
  apply FinDist.expect_mono
  intro i
  split
  · rename_i h
    rw [h, sub_self]
  · exact hw i a

/-- Matching the informed action earns zero and a mistake costs the entire stake. -/
def penalty (w : I → ℝ) (f : I → A) (i : I) (a : A) : ℝ :=
  if f i = a then 0 else -w i

/-- One payoff table simultaneously attains every comparator's exposure. -/
theorem penalty_exact (μ : FinDist I) (w : I → ℝ) (f : I → A) (hw : ∀ i, 0 ≤ w i) :
    (∀ i a, penalty w f i a ≤ penalty w f i (f i)) ∧
    (∀ i a, penalty w f i (f i) - penalty w f i a ≤ w i) ∧
    ∀ a, loss μ (penalty w f) f a = exposure μ w f a := by
  refine ⟨?_, ?_, ?_⟩
  · intro i a
    by_cases h : f i = a <;> simp [penalty, h, hw i]
  · intro i a
    by_cases h : f i = a <;> simp [penalty, h, hw i]
  · intro a
    unfold loss exposure
    rw [← FinDist.expect_sub]
    congr 1
    funext i
    by_cases h : f i = a <;> simp [penalty, h]

/-- At fixed policy and stakes there is a least exposure, attained as the optimal
pruning loss of the penalty table. It bounds the loss of every admissible table. -/
theorem sharp_envelope [Finite A] [Nonempty A] (μ : FinDist I) (w : I → ℝ)
    (f : I → A) (hw : ∀ i, 0 ≤ w i) :
    ∃ b, (∀ a, μ.expect (fun i ↦ penalty w f i a) ≤ μ.expect (fun i ↦ penalty w f i b)) ∧
      (∀ a, exposure μ w f b ≤ exposure μ w f a) ∧
      loss μ (penalty w f) f b = exposure μ w f b ∧
      ∀ (u : I → A → ℝ) (c : A), (∀ i a, u i (f i) - u i a ≤ w i) →
        (∀ a, μ.expect (fun i ↦ u i a) ≤ μ.expect (fun i ↦ u i c)) →
        loss μ u f c ≤ exposure μ w f b := by
  obtain ⟨_, b, _, hb⟩ := exists_plans μ (penalty w f)
  obtain ⟨_, hbound, heq⟩ := penalty_exact μ w f hw
  refine ⟨b, hb, ?_, heq b, fun u c hu hc ↦ loss_le_exposure μ u f c w hu hc b⟩
  intro a
  rw [← heq b]
  exact loss_le_exposure μ (penalty w f) f b w hbound hb a

/-- Combine conditional certificates using the law of the retained report. -/
theorem aggregate {X : Type*} [Fintype X] (π : FinDist X) (μ : X → FinDist I)
    (u : X → I → A → ℝ) (f : X → I → A) (b : X → A) (w : X → I → ℝ)
    (hw : ∀ x i a, u x i (f x i) - u x i a ≤ w x i)
    (hb : ∀ x a, (μ x).expect (fun i ↦ u x i a) ≤ (μ x).expect (fun i ↦ u x i (b x)))
    (a : X → A) :
    π.expect (fun x ↦ loss (μ x) (u x) (f x) (b x)) ≤
      π.expect (fun x ↦ exposure (μ x) (w x) (f x) (a x)) :=
  π.expect_mono _ _ fun x ↦ loss_le_exposure _ _ _ _ _ (hw x) (hb x) (a x)

/-- Predict the parity of two independent fair bits. Correct predictions earn one. -/
def parityPay (x i a : Bool) : ℝ := if xor x i = a then 1 else 0

/-- Each retained bit leaves every fixed action tied. The informed rule earns one,
and the loss and the smallest unit-stake exposure are both one half. -/
theorem xor_tight (x a : Bool) :
    (∀ i b, parityPay x i b ≤ parityPay x i (xor x i)) ∧
    (∀ i b, parityPay x i (xor x i) - parityPay x i b ≤ 1) ∧
    FinDist.uniform.expect (fun i ↦ parityPay x i a) = (1 : ℝ) / 2 ∧
    loss FinDist.uniform (parityPay x) (xor x) a = 1 / 2 ∧
    exposure FinDist.uniform (fun _ ↦ 1) (xor x) a = 1 / 2 := by
  simp only [loss, exposure, FinDist.expect_uniform, Fintype.expect_eq_sum_div_card,
    Fintype.sum_bool]
  cases x <;> cases a <;> norm_num [parityPay, Bool.forall_bool]

end MathEconLib.Examples.Decision.FeaturePruning
