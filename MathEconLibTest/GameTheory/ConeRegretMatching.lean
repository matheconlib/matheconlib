/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Regret matching in a two-action guessing game

The learner's initial probability is supplied. Subsequent play normalizes the positive parts
of cumulative signed gains, with probability one half at zero positive mass.
The two-move example was suggested by Jingyuan Li in the review of MathEconLib PR #1705.
-/

open MathEconLib.GameTheory.Approachability

set_option linter.privateModule false

private abbrev Scores := EuclideanSpace ℝ (Fin 2)

private def orthant : Set Scores := {s | ∀ i, s i ≤ 0}

private theorem convex_orthant : Convex ℝ orthant := by
  intro s hs t ht a b ha hb _ i
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hs i))
    (mul_nonpos_of_nonneg_of_nonpos hb (ht i))

private theorem closed_orthant : IsClosed orthant := by
  have heq : orthant = ⋂ i : Fin 2, {s : Scores | s i ≤ 0} := by
    ext s
    simp [orthant]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_le (PiLp.continuous_apply 2 _ i) continuous_const

private noncomputable def project (s : Scores) : Scores :=
  WithLp.toLp 2 (fun i ↦ min (s i) 0)

private noncomputable def positiveScore (s : Scores) (i : Fin 2) : ℝ := max (s i) 0

private theorem residual_apply (s : Scores) (i : Fin 2) :
    (s - project s) i = positiveScore s i := by
  change s i - min (s i) 0 = max (s i) 0
  rcases le_total (s i) 0 with h | h
  · simp [min_eq_left h, max_eq_right h]
  · simp [min_eq_right h, max_eq_left h]

private theorem project_mem (s : Scores) : project s ∈ orthant :=
  fun i ↦ min_le_right (s i) 0

private theorem project_minimizes (s : Scores) :
    ‖s - project s‖ = ⨅ w : orthant, ‖s - w‖ := by
  refine (norm_eq_iInf_iff_real_inner_le_zero convex_orthant (project_mem s)).mpr ?_
  intro w hw
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  have term (i : Fin 2) : inner ℝ ((s - project s) i) ((w - project s) i) ≤ 0 := by
    rw [Real.inner_apply, residual_apply]
    change max (s i) 0 * (w i - min (s i) 0) ≤ 0
    rcases le_total (s i) 0 with h | h
    · simp [max_eq_right h]
    · simpa [min_eq_right h, max_eq_left h] using mul_nonpos_of_nonneg_of_nonpos h (hw i)
  exact add_nonpos (term 0) (term 1)

private noncomputable def matchProb (s : Scores) : Set.Icc (0 : ℝ) 1 := by
  let mass := positiveScore s 0 + positiveScore s 1
  refine ⟨if mass = 0 then 1 / 2 else positiveScore s 0 / mass, ?_⟩
  have h₀ : 0 ≤ positiveScore s 0 := le_max_right _ _
  have h₁ : 0 ≤ positiveScore s 1 := le_max_right _ _
  by_cases h : mass = 0
  · norm_num [h]
  · have hm : 0 < mass := (add_nonneg h₀ h₁).lt_of_ne (Ne.symm h)
    simp only [h, ite_false, Set.mem_Icc]
    exact ⟨div_nonneg h₀ hm.le, (div_le_one hm).2 (le_add_of_nonneg_right h₁)⟩

private noncomputable def gains (p : Set.Icc (0 : ℝ) 1) (b : Bool) : Scores :=
  if b then !₂[1 - (p : ℝ), -(p : ℝ)] else !₂[(p : ℝ) - 1, (p : ℝ)]

private theorem norm_gains_le_one (p : Set.Icc (0 : ℝ) 1) (b : Bool) : ‖gains p b‖ ≤ 1 := by
  have hsq : (p : ℝ) ^ 2 ≤ p := by nlinarith [p.2.1, p.2.2]
  have hn : ‖gains p b‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    cases b <;> simp [gains] <;> nlinarith
  nlinarith [norm_nonneg (gains p b)]

private theorem inner_matchProb_gains (s : Scores) (b : Bool) :
    inner ℝ (s - project s) (gains (matchProb s) b) = 0 := by
  let mass := positiveScore s 0 + positiveScore s 1
  have h : (matchProb s : ℝ) * mass = positiveScore s 0 := by
    by_cases hm : mass = 0
    · rw [hm, mul_zero]
      have h₀ : 0 ≤ positiveScore s 0 := le_max_right _ _
      have h₁ : 0 ≤ positiveScore s 1 := le_max_right _ _
      dsimp [mass] at hm
      linarith
    · change (if mass = 0 then 1 / 2 else positiveScore s 0 / mass) * mass = _
      rw [ite_eq_right hm, div_mul_cancel₀ _ hm]
  dsimp [mass] at h
  rw [PiLp.inner_apply, Fin.sum_univ_two, residual_apply, residual_apply]
  cases b <;> simp [gains] <;> linarith

private noncomputable def cumulative (p₀ : Set.Icc (0 : ℝ) 1) (b : ℕ → Bool) : ℕ → Scores
  | 0 => 0
  | n + 1 =>
    let s := cumulative p₀ b n
    s + gains (if n = 0 then p₀ else matchProb s) (b n)

-- Both signed cumulative gains are at most √T, including the supplied round-zero play.
example (p₀ : Set.Icc (0 : ℝ) 1) (b : ℕ → Bool) {T : ℕ} (hT : 0 < T) (i : Fin 2) :
    cumulative p₀ b T i ≤ Real.sqrt T := by
  let S := cumulative p₀ b
  have step (n : ℕ) :
      (⨅ w : orthant, ‖S (n + 1) - w‖) ^ 2 ≤
        (⨅ w : orthant, ‖S n - w‖) ^ 2 + 1 ^ 2 := by
    let p := if n = 0 then p₀ else matchProb (S n)
    have hinner : inner ℝ (S n - project (S n)) (gains p (b n)) ≤ 0 := by
      by_cases hn : n = 0
      · subst n
        have hproj₀ : project 0 = 0 := by
          ext i
          change min 0 0 = (0 : ℝ)
          simp
        simp only [show S 0 = 0 from rfl, hproj₀, sub_zero, inner_zero_left, le_refl]
      · rw [show p = matchProb (S n) by simp [p, hn], inner_matchProb_gains]
    change (⨅ w : orthant, ‖S n + gains p (b n) - w‖) ^ 2 ≤ _
    exact (sq_inf_norm_add_le (project_mem (S n)) (project_minimizes (S n)) hinner).trans
      (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) (norm_gains_le_one p (b n)) 2) _)
  obtain ⟨v, hv, hdist⟩ := cone_average_bound convex_orthant closed_orthant
    (by intro j; simp) (by
      intro c hc w hw j
      exact mul_nonpos_of_nonneg_of_nonpos hc (hw j)) zero_le_one S rfl step hT
  have hi := (le_abs_self _).trans ((PiLp.norm_apply_le ((T : ℝ)⁻¹ • S T - v) i).trans hdist)
  have hvi := hv i
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ← div_eq_inv_mul] at hi
  have havg : S T i / (T : ℝ) ≤ 1 / Real.sqrt T := by linarith
  have hpos : 0 < (T : ℝ) := by exact_mod_cast hT
  calc
    S T i ≤ (1 / Real.sqrt T) * T := (div_le_iff₀ hpos).mp havg
    _ = Real.sqrt T := by
      rw [div_mul_eq_mul_div₀, one_mul, div_eq_iff (Real.sqrt_pos.2 hpos).ne', ← sq,
        Real.sq_sqrt hpos.le]
