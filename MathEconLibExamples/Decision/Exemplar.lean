/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators

/-!
# Welfare guarantees for shared feature weights

A decision maker receives a nonnegative gain for selecting the correct action. A score sums
coefficients of matching exemplar-feature pairs. An action must beat the combined rival score.
Mistakes and abstention pay zero. Each action can have many independently weighted exemplars.
An unavailable exemplar can be represented by a row that never matches.

The scoring rule is adapted from Yu. I. Zhuravlev and A. F. Mukhamedgaliev (1976),
*The coding of information that is optimal with respect to the accuracy of the prediction*,
ZhVMiMF 16, 1551–1558, §3, p. 1556.
[English version](https://doi.org/10.1016/0041-5553(76)90051-3).
Nonnegative product budgets and the welfare comparison are additional modeling choices.
The example takes feature matches as given and does not formalize the search heuristic.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.Decision.Exemplar

open Finset MathEconLib.Probability

variable {C H J R I : Type*}

/-- Products share a feature profile across all actions and exemplars. -/
def products [Fintype R] (w : R → C → H → ℝ) (x : R → J → ℝ)
    (c : C) (h : H) (j : J) : ℝ :=
  ∑ t, w t c h * x t j

open Classical in
/-- The score of action c at observation i under a free coefficient table. -/
def score [Fintype H] [Fintype J] (a : I → C → H → J → Prop) (M : C → H → J → ℝ)
    (i : I) (c : C) : ℝ :=
  ∑ j, ∑ h, if a i c h j then M c h j else 0

open Classical in
/-- A strict majority, with no winner when all scores vanish. -/
def wins [Fintype C] (s : C → ℝ) (c : C) : Prop :=
  ∑ d ∈ univ.erase c, s d < s c

open Classical in
/-- Payoff on correct decisions only. -/
def reward [Fintype C] [Fintype H] [Fintype J] (a : I → C → H → J → Prop)
    (y : I → C) (g : I → ℝ) (M : C → H → J → ℝ) (i : I) : ℝ :=
  if wins (score a M i) (y i) then g i else 0

variable [Fintype C] [Fintype H] [Fintype J]

omit [Fintype C] in
theorem score_nonneg (a : I → C → H → J → Prop) {M : C → H → J → ℝ}
    (hM : ∀ c h j, 0 ≤ M c h j) (i : I) (c : C) : 0 ≤ score a M i c := by
  classical
  refine sum_nonneg fun j _ ↦ sum_nonneg fun h _ ↦ ?_
  split
  · exact hM c h j
  · exact le_rfl

open Classical in
/-- One profile focused on a single action. -/
def focus (c d : C) (_h : H) (_j : J) : ℝ := if d = c then 1 else 0

theorem focus_wins (a : I → C → H → J → Prop) {M : C → H → J → ℝ}
    (hM : ∀ c h j, 0 ≤ M c h j) (i : I) (c : C) (h : wins (score a M i) c) :
    wins (score a (focus c) i) c := by
  classical
  have hp : 0 < score a M i c :=
    lt_of_le_of_lt (sum_nonneg fun d _ ↦ score_nonneg a hM i d) h
  have exists_match : ∃ j e, a i c e j := by
    by_contra hn
    have hn' : ∀ j e, ¬ a i c e j := fun j e h' ↦ hn ⟨j, e, h'⟩
    simp [score, hn'] at hp
  obtain ⟨j, e, he⟩ := exists_match
  have hr : ∑ d ∈ univ.erase c, score a (focus c) i d = 0 := by
    exact sum_eq_zero fun d hd ↦ by simp [score, focus, (mem_erase.mp hd).1]
  unfold wins
  rw [hr]
  have nn : ∀ j' e', 0 ≤ (if a i c e' j' then focus c c e' j' else 0) := by
    intro j' e'
    split <;> simp [focus]
  unfold score
  refine sum_pos' (fun j' _ ↦ sum_nonneg fun e' _ ↦ nn j' e') ⟨j, mem_univ _, ?_⟩
  exact sum_pos' (fun e' _ ↦ nn j e') ⟨e, mem_univ _, by simp [he, focus]⟩

/-- One shared product suffices to preserve at least one kth of expected reward,
even with arbitrary matching and independently weighted exemplars. -/
theorem guarantee [Nonempty C] [Fintype I] (μ : FinDist I)
    (a : I → C → H → J → Prop) (y : I → C) (g : I → ℝ) (hg : ∀ i, 0 ≤ g i)
    (M : C → H → J → ℝ) (hM : ∀ c h j, 0 ≤ M c h j) :
    ∃ c : C, μ.expect (reward a y g M) ≤
      Fintype.card C * μ.expect (reward a y g (focus c)) := by
  classical
  let p := fun c : C ↦ reward a y g (focus c)
  have nn : ∀ c i, 0 ≤ p c i := by
    intro c i
    unfold p reward
    split
    · exact hg i
    · exact le_rfl
  have bound : ∀ i, reward a y g M i ≤ ∑ c, p c i := by
    intro i
    refine le_trans ?_ (single_le_sum (f := fun c ↦ p c i)
      (fun c _ ↦ nn c i) (mem_univ (y i)))
    unfold reward
    split
    · rename_i h
      simp [p, reward, focus_wins a hM i (y i) h]
    · exact nn _ _
  obtain ⟨c, _, hc⟩ := exists_max_image univ (fun d ↦ μ.expect (p d)) univ_nonempty
  refine ⟨c, (μ.expect_mono _ _ bound).trans ?_⟩
  calc
    _ = ∑ d, μ.expect (p d) := by
      simp only [FinDist.expect_eq_sum, smul_eq_mul, mul_sum]
      rw [sum_comm]
    _ ≤ ∑ _d : C, μ.expect (p c) := sum_le_sum hc
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

omit [Fintype C] [Fintype H] [Fintype J] in
/-- The same policy is implementable at every positive budget, by zero padding. -/
theorem focus_products [Fintype R] (t₀ : R) (c : C) :
    ∃ (w : R → C → H → ℝ) (x : R → J → ℝ), (∀ t d h, 0 ≤ w t d h) ∧
      (∀ t j, 0 ≤ x t j) ∧ products w x = focus c := by
  classical
  refine ⟨fun _ d _ ↦ if d = c then 1 else 0, fun t _ ↦ if t = t₀ then 1 else 0,
    fun _ d _ ↦ ?_, fun t _ ↦ ?_, ?_⟩
  · by_cases e : d = c <;> simp [e]
  · by_cases e : t = t₀ <;> simp [e]
  · funext d h j
    simp [products, focus]

/-- The welfare guarantee in the same product coordinates as the constrained problem. -/
theorem shared_guarantee [Nonempty C] [Fintype I] [Fintype R] (t₀ : R) (μ : FinDist I)
    (a : I → C → H → J → Prop) (y : I → C) (g : I → ℝ) (hg : ∀ i, 0 ≤ g i)
    (M : C → H → J → ℝ) (hM : ∀ c h j, 0 ≤ M c h j) :
    ∃ (w : R → C → H → ℝ) (x : R → J → ℝ),
      (∀ t d h, 0 ≤ w t d h) ∧ (∀ t j, 0 ≤ x t j) ∧
      μ.expect (reward a y g M) ≤ Fintype.card C * μ.expect (reward a y g (products w x)) := by
  obtain ⟨c, bound⟩ := guarantee μ a y g hg M hM
  obtain ⟨w, x, hw, hx, eq⟩ := focus_products (H := H) (J := J) t₀ c
  exact ⟨w, x, hw, hx, by rw [eq]; exact bound⟩

end MathEconLib.Examples.Decision.Exemplar
