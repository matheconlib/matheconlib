/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.StochasticBellman

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Discounted planning with errors in rewards and transitions

When the two transition laws overlap, compare continuation values at the same
state on their common mass. Only the unmatched mass requires a cross-state bound.
The resulting comparison permits different error budgets on different actions.

Adapted from Sam Lobel and Ronald Parr, *An Optimal Tightness Bound for the
Simulation Lemma* (2024), §3, especially §§3.4–3.5, <https://arxiv.org/abs/2406.16249>.
Here `tv` is half the L¹ distance. We use finite Bellman equations, a one-sided
comparison with nested menus, and a direct maximum argument on continuation values.
The policy bound allows a suboptimal planning policy. It does not require any
mixing assumption.
-/

@[expose] public section

open MathEconLib.Probability NNReal

namespace MathEconLib.DynamicProgramming.StochasticBellman

variable {S A : Type*} [Fintype S]

/-- Compare two expectations. Common mass pays the same-state bound `D`, while
unmatched mass pays the cross-state bound `C`. -/
theorem expect_sub_le_overlap (p q : FinDist S) (f g : S → ℝ) {D C : ℝ}
    (hd : ∀ i, f i - g i ≤ D) (hc : ∀ i j, f i - g j ≤ C) :
    p.expect f - q.expect g ≤ D + tv p q * (C - D) := by
  obtain ⟨z, _⟩ := p.exists_pmf_pos
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ g ⟨z, Finset.mem_univ _⟩
  let t := g j
  have point (i : S) :
      p.pmf i * (f i - t) - q.pmf i * (g i - t) ≤ p.pmf i * D +
        ((p.pmf i - q.pmf i) + |p.pmf i - q.pmf i|) * ((C - D) / 2) := by
    rcases le_total (p.pmf i) (q.pmf i) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      have ht : 0 ≤ g i - t := sub_nonneg.mpr (hj i (Finset.mem_univ _))
      linarith only [mul_le_mul_of_nonneg_left (hd i) (p.nonneg i),
        mul_le_mul_of_nonneg_right h ht]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      have ht : f i - t ≤ C := hc i j
      linarith only [mul_le_mul_of_nonneg_left (hd i) (q.nonneg i),
        mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr h)]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ point i)
  have shift (r : FinDist S) (u : S → ℝ) :
      (∑ i, r.pmf i * (u i - t)) = r.expect u - t := by
    simp only [FinDist.expect_eq_sum, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, r.sum_one, one_mul]
  rw [Finset.sum_sub_distrib, shift, shift, Finset.sum_add_distrib, ← Finset.sum_mul,
    p.sum_one, ← Finset.sum_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, p.sum_one, q.sum_one] at hs
  unfold tv
  linarith only [hs]

variable (M N : Model S A) (β : ℝ≥0) (hβ : β < 1)

include hβ

/-- A proposed value difference `B` can be checked separately at each action.
`R` bounds a one-period reward difference even across states. The benchmark `N`
may offer more actions. Only common actions need a transition comparison. -/
theorem value_sub_le_of_model_budget {R B : ℝ}
    (hm : ∀ s, M.menu s ⊆ N.menu s)
    (hr : ∀ s, ∀ a ∈ M.menu s, ∀ t, ∀ b ∈ N.menu t, M.reward s a - N.reward t b ≤ R)
    (hc : ∀ s, ∀ a ∈ M.menu s, M.reward s a - N.reward s a +
      (β : ℝ) * tv (M.row s a) (N.row s a) * (R / (1 - (β : ℝ)) - B) ≤
        (1 - (β : ℝ)) * B) (s : S) :
    valueFunction M β hβ s - valueFunction N β hβ s ≤ B := by
  let x := valueFunction M β hβ
  let y := valueFunction N β hβ
  have hb : (β : ℝ) < 1 := hβ
  have cross (i j : S) : x i - y j ≤ R / (1 - (β : ℝ)) := by
    let gap := fun z : S × S ↦ x z.1 - y z.2
    obtain ⟨⟨k, l⟩, _, hmax⟩ := Finset.exists_max_image Finset.univ gap
      ⟨(i, j), Finset.mem_univ _⟩
    refine (hmax (i, j) (Finset.mem_univ _)).trans ?_
    obtain ⟨a, ha, he⟩ := attained M β x k
    obtain ⟨b, hmem, hf⟩ := attained N β y l
    have hx : x k = score M β x k a := (congrFun (fixed M β hβ) k).symm.trans he
    have hy : y l = score N β y l b := (congrFun (fixed N β hβ) l).symm.trans hf
    have h := cross_expect (M.row k a) (N.row l b) x y (D := x k - y l)
      (fun r t ↦ hmax (r, t) (Finset.mem_univ _))
    apply (le_div_iff₀ (sub_pos.mpr hb)).mpr
    dsimp only [gap, score] at hx hy ⊢
    linarith only [hx, hy, hr k a ha l b hmem, mul_le_mul_of_nonneg_left h β.coe_nonneg]
  obtain ⟨k, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun i ↦ x i - y i)
    ⟨s, Finset.mem_univ _⟩
  refine (hmax s (Finset.mem_univ _)).trans ?_
  obtain ⟨a, ha, he⟩ := attained M β x k
  have hx : x k = score M β x k a := (congrFun (fixed M β hβ) k).symm.trans he
  have hy : score N β y k a ≤ y k :=
    (score_le_bellman N β y k (hm k ha)).trans_eq (congrFun (fixed N β hβ) k)
  have h := expect_sub_le_overlap (M.row k a) (N.row k a) x y (D := x k - y k)
    (fun i ↦ hmax i (Finset.mem_univ _)) cross
  have ht : 0 ≤ tv (M.row k a) (N.row k a) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by norm_num)
  apply le_of_mul_le_mul_left _ (add_pos_of_pos_of_nonneg (sub_pos.mpr hb)
    (mul_nonneg β.coe_nonneg ht))
  unfold score at hx hy
  linarith only [hx, hy, hc k a ha, mul_le_mul_of_nonneg_left h β.coe_nonneg]

/-- Uniform one-sided bound. A row error of zero leaves `ε / (1 - β)`. The
denominator accounts for the overlap of the transition laws at every step. -/
theorem value_sub_le_of_model_error {R ε δ : ℝ} (he : ε ≤ R) (hd : 0 ≤ δ)
    (hm : ∀ s, M.menu s ⊆ N.menu s)
    (hr : ∀ s, ∀ a ∈ M.menu s, ∀ t, ∀ b ∈ N.menu t, M.reward s a - N.reward t b ≤ R)
    (hf : ∀ s, ∀ a ∈ M.menu s, M.reward s a - N.reward s a ≤ ε)
    (ht : ∀ s, ∀ a ∈ M.menu s, tv (M.row s a) (N.row s a) ≤ δ) (s : S) :
    valueFunction M β hβ s - valueFunction N β hβ s ≤
      (ε + (β : ℝ) * δ * (R / (1 - (β : ℝ)))) / (1 - (β : ℝ) + (β : ℝ) * δ) := by
  let C := R / (1 - (β : ℝ))
  let B := (ε + (β : ℝ) * δ * C) / (1 - (β : ℝ) + (β : ℝ) * δ)
  have hb : (β : ℝ) < 1 := hβ
  have hp := add_pos_of_pos_of_nonneg (sub_pos.mpr hb) (mul_nonneg β.coe_nonneg hd)
  have hc : C * (1 - (β : ℝ)) = R := div_mul_cancel₀ _ (sub_pos.mpr hb).ne'
  have eqn : B * (1 - (β : ℝ) + (β : ℝ) * δ) = ε + (β : ℝ) * δ * C :=
    div_mul_cancel₀ _ hp.ne'
  have hbc : B ≤ C := (div_le_iff₀ hp).mpr (by linarith only [he, hc])
  refine value_sub_le_of_model_budget M N β hβ (B := B) hm hr ?_ s
  intro i a ha
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (ht i a ha) β.coe_nonneg) (sub_nonneg.mpr hbc)
  change M.reward i a - N.reward i a + _ * (C - B) ≤ _
  linarith only [h, hf i a ha, eqn]

/-- Deploy the same feasible policy in two models with common menus. Its regret
under `M` is at most its regret under `N` plus two prediction allowances. The
cross-state bound holds, for example, for both rewards in one interval of length R. -/
theorem policy_loss_le_of_model_error {R ε δ : ℝ} (he : ε ≤ R) (hd : 0 ≤ δ)
    (hm : M.menu = N.menu)
    (hr : ∀ s, ∀ a ∈ M.menu s, ∀ t, ∀ b ∈ N.menu t, |M.reward s a - N.reward t b| ≤ R)
    (hf : ∀ s, ∀ a ∈ M.menu s, |M.reward s a - N.reward s a| ≤ ε)
    (ht : ∀ s, ∀ a ∈ M.menu s, tv (M.row s a) (N.row s a) ≤ δ)
    (π : S → A) (ha : ∀ s, π s ∈ M.menu s) (x y : S → ℝ)
    (hx : policyStep M β π x = x) (hy : policyStep N β π y = y) (s : S) :
    valueFunction M β hβ s - x s ≤ valueFunction N β hβ s - y s +
      2 * ((ε + (β : ℝ) * δ * (R / (1 - (β : ℝ)))) / (1 - (β : ℝ) + (β : ℝ) * δ)) := by
  have top := value_sub_le_of_model_error M N β hβ he hd (fun i ↦ by rw [hm])
    (fun i a hi j b hj ↦ (le_abs_self _).trans (hr i a hi j b hj))
    (fun i a hi ↦ (le_abs_self _).trans (hf i a hi)) ht s
  let restrict := fun P : Model S A ↦ { P with
    menu := fun i ↦ {π i}
    available := fun i ↦ ⟨π i, Finset.mem_singleton_self _⟩ }
  have ev (P : Model S A) (v : S → ℝ) (h : policyStep P β π v = v) :
      valueFunction (restrict P) β hβ = v := by
    symm
    apply (contracts (restrict P) β hβ).fixedPoint_unique
    funext i
    obtain ⟨a, hi, heq⟩ := attained (restrict P) β v i
    have : a = π i := Finset.mem_singleton.mp hi
    subst a
    exact heq.trans (congrFun h i)
  have bottom := value_sub_le_of_model_error (restrict N) (restrict M) β hβ he hd
    (fun _ ↦ fun _ h ↦ h)
    (by
      intro i a hi j b hj
      have hai : a = π i := Finset.mem_singleton.mp hi
      have hbj : b = π j := Finset.mem_singleton.mp hj
      subst a b
      change N.reward i (π i) - M.reward j (π j) ≤ R
      linarith only [(abs_le.mp (hr j _ (ha j) i _ (by rw [← hm]; exact ha i))).1])
    (by
      intro i a hi
      have hai : a = π i := Finset.mem_singleton.mp hi
      subst a
      change N.reward i (π i) - M.reward i (π i) ≤ ε
      linarith only [(abs_le.mp (hf i _ (ha i))).1])
    (by
      intro i a hi
      have hai : a = π i := Finset.mem_singleton.mp hi
      subst a
      change tv (N.row i (π i)) (M.row i (π i)) ≤ δ
      simpa only [tv, abs_sub_comm] using ht i _ (ha i)) s
  rw [ev N y hy, ev M x hx] at bottom
  linarith only [top, bottom]

end MathEconLib.DynamicProgramming.StochasticBellman
