/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.StochasticBellman

import Mathlib.Tactic.Linarith

/-!
# The cost of a mistaken reward table

Keep menus and transition laws fixed as in [#502](https://github.com/matheconlib/matheconlib/issues/502).
Take `M.reward` to be the correction to a reported flow payoff `r`. The same stationary
policy is evaluated under both payoffs. Its regret can increase by at most the difference
between the largest and smallest discounted correction attainable from the starting state.

* Two tables bounding discounted corrections from above and below suffice to certify a
  policy even when it was only approximately optimal for the reported payoffs.
* The exact worst loss over reported payoffs and their optimal policies is attained in
  all states at once. The witness uses a tie in the reported model.
* The bound vanishes everywhere exactly for a discounted potential difference on
  feasible actions. There are no restrictions on corrections outside the menus.

The tables below use the existing `Model`, `policyStep` and `valueFunction` conventions.
The discount can be zero. No mixing or irreducibility assumption is used.
-/

@[expose] public section

open MathEconLib.Probability NNReal

namespace MathEconLib.DynamicProgramming.StochasticBellman

variable {S A : Type*} [Fintype S] (M : Model S A) (β : ℝ≥0) (hβ : β < 1)
include hβ

private theorem compare_rows (d : S → ℝ)
    (h : ∀ s, ∃ a, d s ≤ (β : ℝ) * (M.row s a).expect d) (s : S) : d s ≤ 0 := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ d ⟨s, Finset.mem_univ _⟩
  apply (hi s (Finset.mem_univ _)).trans
  obtain ⟨a, ha⟩ := h i
  have he := (M.row i a).expect_mono d (fun _ ↦ d i) (fun j ↦ hi j (Finset.mem_univ _))
  rw [FinDist.expect_const] at he
  by_contra! hp
  have hb : (β : ℝ) < 1 := hβ
  exact (ha.trans (mul_le_mul_of_nonneg_left he β.coe_nonneg)).not_gt
    (by simpa using mul_lt_mul_of_pos_right hb hp)

private theorem score_le_value (s : S) {a : A} (ha : a ∈ M.menu s) :
    score M β (valueFunction M β hβ) s a ≤ valueFunction M β hβ s := by
  simpa only [fixed M β hβ] using score_le_bellman M β (valueFunction M β hβ) s ha

/-- If every flow correction lies between two discounted potential differences,
the implemented policy's regret rises by at most the difference of the potentials.
The input tables `v` and `w` evaluate the same feasible policy before and after correction. -/
theorem policy_loss_le_of_reward_bounds (r : S → A → ℝ) (π : S → A) (v w L U : S → ℝ)
    (ha : ∀ s, π s ∈ M.menu s)
    (hv : policyStep { M with reward := r } β π v = v)
    (hw : policyStep { M with reward := r + M.reward } β π w = w)
    (hl : ∀ s, ∀ a ∈ M.menu s, L s ≤ score M β L s a)
    (hu : ∀ s, ∀ a ∈ M.menu s, score M β U s a ≤ U s) (s : S) :
    valueFunction { M with reward := r + M.reward } β hβ s - w s ≤
      valueFunction { M with reward := r } β hβ s - v s + (U s - L s) := by
  let X := valueFunction { M with reward := r + M.reward } β hβ
  let Y := valueFunction { M with reward := r } β hβ
  have top : (X s - Y s) - U s ≤ 0 := by
    refine compare_rows M β hβ (fun i ↦ (X i - Y i) - U i) ?_ s
    intro i
    obtain ⟨a, hmem, he⟩ := attained { M with reward := r + M.reward } β X i
    have hx : X i = score { M with reward := r + M.reward } β X i a :=
      (congrFun (fixed _ β hβ) i).symm.trans he
    have hy := score_le_value { M with reward := r } β hβ i (a := a) hmem
    specialize hu i a hmem
    refine ⟨a, ?_⟩
    rw [FinDist.expect_sub, FinDist.expect_sub]
    dsimp only [X, Y, score, Pi.add_apply] at hx hy hu ⊢
    linarith only [hx, hy, hu]
  have bottom : L s - (w s - v s) ≤ 0 := by
    refine compare_rows M β hβ (fun i ↦ L i - (w i - v i)) ?_ s
    intro i
    refine ⟨π i, ?_⟩
    have hx := congrFun hv i
    have hy := congrFun hw i
    specialize hl i (π i) (ha i)
    rw [FinDist.expect_sub, FinDist.expect_sub]
    dsimp only [policyStep, score, Pi.add_apply] at hx hy hl ⊢
    linarith only [hx, hy, hl]
  change X s - w s ≤ Y s - v s + (U s - L s)
  linarith only [top, bottom]

omit hβ in
private theorem neg_score (v : S → ℝ) (s : S) (a : A) :
    score M β (-v) s a = -score { M with reward := -M.reward } β v s a := by
  have he := (M.row s a).expect_sub (fun _ ↦ (0 : ℝ)) v
  rw [FinDist.expect_const] at he
  simp only [zero_sub] at he
  change (M.row s a).expect (-v) = - (M.row s a).expect v at he
  simp only [score, Pi.neg_apply, he, mul_neg, neg_add, neg_neg]

private theorem value_of_equal_scores (v : S → ℝ)
    (h : ∀ s, ∀ a ∈ M.menu s, score M β v s a = v s) :
    valueFunction M β hβ = v := by
  symm
  apply (contracts M β hβ).fixedPoint_unique
  funext s
  obtain ⟨a, ha, he⟩ := attained M β v s
  exact he.trans (h s a ha)

/-- The greatest possible loss from optimizing the reported rewards and implementing
the chosen policy under corrected rewards. Both auxiliary value functions use only
the correction and the fixed menus and transitions. One report and one feasible
policy attain the maximum simultaneously at every state. Ties are allowed. -/
theorem worst_reward_loss :
    IsGreatest {loss : S → ℝ | ∃ (r : S → A → ℝ) (π : S → A) (w : S → ℝ),
      (∀ s, π s ∈ M.menu s) ∧
      policyStep { M with reward := r } β π (valueFunction { M with reward := r } β hβ) =
        valueFunction { M with reward := r } β hβ ∧
      policyStep { M with reward := r + M.reward } β π w = w ∧
      loss = valueFunction { M with reward := r + M.reward } β hβ - w}
      (valueFunction M β hβ + valueFunction { M with reward := -M.reward } β hβ) := by
  let N := { M with reward := -M.reward }
  let W := valueFunction N β hβ
  constructor
  · choose π ha he using attained N β W
    have hz : valueFunction { M with reward := 0 } β hβ = 0 := by
      apply value_of_equal_scores
      intro s a _
      simp [score, show (0 : S → ℝ) = fun _ ↦ 0 from rfl, FinDist.expect_const]
    refine ⟨0, π, -W, ha, ?_, ?_, ?_⟩
    · rw [hz]
      funext s
      simp [policyStep, score, show (0 : S → ℝ) = fun _ ↦ 0 from rfl, FinDist.expect_const]
    · rw [zero_add]
      funext s
      change score M β (-W) s (π s) = -W s
      rw [neg_score]
      exact congrArg Neg.neg ((he s).symm.trans (congrFun (fixed N β hβ) s))
    · rw [zero_add, sub_neg_eq_add]
  · rintro _ ⟨r, π, w, ha, hv, hw, rfl⟩ s
    have h := policy_loss_le_of_reward_bounds M β hβ r π _ w (-W) (valueFunction M β hβ)
      ha hv hw (fun i a hi ↦ by
        rw [neg_score]
        exact neg_le_neg (score_le_value N β hβ i hi)) (fun i a hi ↦
          score_le_value M β hβ i hi) s
    simpa only [sub_self, zero_add, Pi.neg_apply, Pi.sub_apply, Pi.add_apply, sub_neg_eq_add]
      using h

/-- The exact loss vector also minimizes the width of any two tables satisfying
the local inequalities. This gives a certificate using just the reported correction,
without choosing a nominal reward or solving for the implemented policy. -/
theorem least_reward_width :
    IsLeast {b : S → ℝ | ∃ L U : S → ℝ,
      (∀ s, ∀ a ∈ M.menu s, L s ≤ score M β L s a) ∧
      (∀ s, ∀ a ∈ M.menu s, score M β U s a ≤ U s) ∧ b = U - L}
      (valueFunction M β hβ + valueFunction { M with reward := -M.reward } β hβ) := by
  let N := { M with reward := -M.reward }
  constructor
  · refine ⟨-valueFunction N β hβ, valueFunction M β hβ, ?_, ?_, ?_⟩
    · intro s a ha
      rw [neg_score]
      exact neg_le_neg (score_le_value N β hβ s ha)
    · exact fun s a ha ↦ score_le_value M β hβ s ha
    · rw [sub_neg_eq_add]
  · rintro _ ⟨L, U, hl, hu, rfl⟩
    obtain ⟨r, π, w, ha, hv, hw, he⟩ := (worst_reward_loss M β hβ).1
    rw [he]
    intro s
    have h := policy_loss_le_of_reward_bounds M β hβ r π _ w L U ha hv hw hl hu s
    simpa only [Pi.sub_apply, sub_self, zero_add] using h

/-- Subtract any discounted potential difference before bounding the remaining
per-period correction in an interval. Only the interval length enters the loss.
Taking `p = 0` and endpoints `-ε, ε` gives the usual twice-error bound. -/
theorem reward_loss_le_of_interval (p : S → ℝ) (l u : ℝ)
    (hl : ∀ s, ∀ a ∈ M.menu s, l ≤ score M β p s a - p s)
    (hu : ∀ s, ∀ a ∈ M.menu s, score M β p s a - p s ≤ u) (s : S) :
    valueFunction M β hβ s + valueFunction { M with reward := -M.reward } β hβ s ≤
      (u - l) / (1 - (β : ℝ)) := by
  let q := fun c : ℝ ↦ c / (1 - (β : ℝ))
  have hb : (β : ℝ) < 1 := hβ
  have shift (c : ℝ) (i : S) (a : A) :
      score M β (fun j ↦ q c + p j) i a - (q c + p i) = score M β p i a - p i - c := by
    have hc : q c * (1 - (β : ℝ)) = c := div_mul_cancel₀ _ (sub_pos.mpr hb).ne'
    rw [score, FinDist.expect_const_add, score]
    linarith only [hc]
  have h := @(least_reward_width M β hβ).2 (fun _ ↦ q u - q l)
  rw [_root_.sub_div]
  refine h ⟨fun i ↦ q l + p i, fun i ↦ q u + p i, ?_, ?_, ?_⟩ s
  · intro i a ha
    exact sub_nonneg.mp ((shift l i a).symm ▸ sub_nonneg.mpr (hl i a ha))
  · intro i a ha
    exact sub_nonpos.mp ((shift u i a).symm ▸ sub_nonpos.mpr (hu i a ha))
  · funext i
    exact (add_sub_add_right_eq_sub _ _ _).symm

/-- Zero worst loss in every state is equivalent to a single table whose discounted
potential difference equals the correction on every feasible action. -/
theorem reward_loss_eq_zero_iff :
    valueFunction M β hβ + valueFunction { M with reward := -M.reward } β hβ = 0 ↔
      ∃ p : S → ℝ, ∀ s, ∀ a ∈ M.menu s,
        M.reward s a = p s - (β : ℝ) * (M.row s a).expect p := by
  let N := { M with reward := -M.reward }
  constructor
  · intro h
    have he : valueFunction M β hβ = -valueFunction N β hβ := eq_neg_of_add_eq_zero_left h
    refine ⟨valueFunction M β hβ, fun s a ha ↦ ?_⟩
    apply eq_sub_iff_add_eq.mpr
    refine le_antisymm (score_le_value M β hβ s ha) ?_
    change valueFunction M β hβ s ≤ score M β (valueFunction M β hβ) s a
    rw [he, neg_score]
    exact neg_le_neg (score_le_value N β hβ s ha)
  · rintro ⟨p, hp⟩
    have hi (s : S) (a : A) (ha : a ∈ M.menu s) : score M β p s a = p s :=
      eq_sub_iff_add_eq.mp (hp s a ha)
    have hn : valueFunction N β hβ = -p := by
      apply value_of_equal_scores
      intro s a ha
      rw [neg_score]
      simpa [N] using congrArg Neg.neg (hi s a ha)
    rw [value_of_equal_scores M β hβ p hi, hn, add_neg_cancel]

end MathEconLib.DynamicProgramming.StochasticBellman
